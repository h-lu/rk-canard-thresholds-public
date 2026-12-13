"""Build a reproducible archive containing the article and the complete verifier."""
import argparse
from hashlib import sha256
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo


def build_archive(destination, sources):
    article = Path(__file__).resolve().parent
    entries = {name: (article / name).read_bytes() for name in sources}
    for line in (article / 'certificate.sha256').read_text().splitlines():
        digest, name = line.split(maxsplit=1)
        data = (article / name).read_bytes()
        if sha256(data).hexdigest() != digest:
            raise ValueError(f'Invalid certificate checksum for {name}')
        entries[name] = data
    if any(Path(name).is_absolute() or '..' in Path(name).parts for name in entries):
        raise ValueError('Archive entries must be relative to the extraction directory')
    entries['SHA256SUMS'] = ''.join(
        f'{sha256(data).hexdigest()}  {name}\n' for name, data in sorted(entries.items())
    ).encode('utf-8')
    destination.parent.mkdir(parents=True, exist_ok=True)
    temporary = destination.with_suffix('.tmp')
    try:
        with ZipFile(temporary, 'w') as archive:
            for name, data in sorted(entries.items()):
                header = ZipInfo(name, (2026, 12, 13, 0, 0, 0))
                header.create_system = 3
                header.external_attr = 0o100644 << 16
                archive.writestr(header, data, compress_type=ZIP_DEFLATED)
        temporary.replace(destination)
    finally:
        temporary.unlink(missing_ok=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('destination', type=Path)
    parser.add_argument('sources', nargs='+')
    args = parser.parse_args()
    build_archive(args.destination, args.sources)
