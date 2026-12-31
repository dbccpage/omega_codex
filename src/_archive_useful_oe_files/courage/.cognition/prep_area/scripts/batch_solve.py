import argparse
import json
import logging
from pathlib import Path
from concurrent.futures import ProcessPoolExecutor, as_completed
import subprocess

logging.basicConfig(level=logging.INFO, format="%(asctime)s [%(levelname)s] %(message)s")

def solve_file(file_path: Path, cwd: Path) -> dict:
    """Run the courage solve pipeline on a single file."""
    cmd = ["python3", "-m", "courage", "solve", "--file", str(file_path)]
    try:
        logging.info(f"Running solve pipeline for: {file_path.name}")
        result = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, check=False)
        if result.returncode == 0:
            return {"file": str(file_path), "status": "success", "output": result.stdout}
        else:
            return {"file": str(file_path), "status": "failed", "error": result.stderr}
    except Exception as e:
        return {"file": str(file_path), "status": "crashed", "error": str(e)}

def batch_process(target_dir: Path, cwd: Path, max_workers: int):
    """Scan directory for .md files and run the pipeline on them concurrently."""
    md_files = list(target_dir.glob("**/*.md"))
    if not md_files:
        logging.warning(f"No .md files found in {target_dir}")
        return

    logging.info(f"Found {len(md_files)} markdown files to process. Starting {max_workers} workers.")
    
    success_count = 0
    fail_count = 0

    with ProcessPoolExecutor(max_workers=max_workers) as executor:
        futures = {executor.submit(solve_file, path, cwd): path for path in md_files}
        
        for future in as_completed(futures):
            res = future.result()
            if res["status"] == "success":
                success_count += 1
                logging.info(f"✅ Success: {res['file']}")
            else:
                fail_count += 1
                logging.error(f"❌ Failed: {res['file']} | Error snippet: {res.get('error', '')[-200:]}")

    logging.info(f"Batch processing complete. Success: {success_count}, Failed: {fail_count}")

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Batch run Omega Engine solve pipeline.")
    parser.add_argument("target_dir", type=str, help="Directory containing .md prompts to digest.")
    parser.add_argument("--workers", type=int, default=2, help="Number of concurrent pipeline executions.")
    args = parser.parse_args()

    project_root = Path(__file__).resolve().parent.parent
    target_path = Path(args.target_dir).resolve()

    if not target_path.exists() or not target_path.is_dir():
        logging.error(f"Target directory does not exist: {target_path}")
        exit(1)

    batch_process(target_path, project_root, args.workers)
