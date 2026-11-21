"""Save or verify the Atlas page's own SVG and TSV downloads.

Run python ops/atlas/export_reconstruction.py [--check] with Python Playwright
and Chromium installed. Then use build_wall_map.py for the print editions.
"""
import argparse
from pathlib import Path
import shutil
import tempfile

from playwright.sync_api import sync_playwright


ATLAS = Path(__file__).resolve().parents[2] / "atlas"
EXPORTS = {
    "fullsvg": "reconstruction_map.svg",
    "stepsout": "reconstruction_steps.tsv",
    "floorout": "reconstruction_floor.tsv",
    "distinctionout": "reconstruction_distinction.tsv",
    "successionout": "reconstruction_succession.tsv",
    "informationout": "reconstruction_information.tsv",
    "tfqmout": "reconstruction_tfqm.tsv",
    "openout": "reconstruction_open.tsv",
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(dir=ATLAS) as temp, sync_playwright() as playwright:
        browser = playwright.chromium.launch(executable_path=shutil.which("chromium"))
        page = browser.new_page()
        url = "http://localhost/reconstruction_map.html"
        page.route(url, lambda route: route.fulfill(path=ATLAS / "reconstruction_map.html", content_type="text/html; charset=utf-8"))
        page.goto(url)
        page.wait_for_function("document.getElementById('scene').textContent !== 'Opening the reconstruction…'")
        if page.locator("#scene").inner_text() == "Could not open the snapshot":
            raise ValueError(page.locator("#detail").inner_text())
        for button, filename in EXPORTS.items():
            with page.expect_download() as result:
                page.locator("#" + button).click()
            download = result.value
            if download.suggested_filename != filename:
                raise ValueError(f"Unexpected filename for {button}: {download.suggested_filename}")
            download.save_as(Path(temp) / filename)
        browser.close()
        for filename in EXPORTS.values():
            generated = Path(temp) / filename
            target = ATLAS / filename
            if args.check:
                if not target.is_file() or target.read_bytes() != generated.read_bytes():
                    raise ValueError(f"Export differs from page: {filename}")
            else:
                generated.replace(target)
            print(filename)


if __name__ == "__main__":
    main()
