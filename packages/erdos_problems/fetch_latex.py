#!/usr/bin/env python3
"""
Script to fetch LaTeX statements for Erdos problems 241-500
"""

import os
import re
import requests
import time
from pathlib import Path

BASE_DIR = Path("/Users/xinranwang/Documents/GitHub/agent_test/container/erdos_problems/problems")
BASE_URL = "https://www.erdosproblems.com/latex/"

def extract_latex_content(html):
    """Extract LaTeX content from HTML response."""
    # Extract content from <div id="content" style="white-space: pre-line;">
    pattern = r'<div id="content"[^>]*>(.*?)</div>'
    match = re.search(pattern, html, re.DOTALL)

    if match:
        content = match.group(1).strip()
        # Remove leading/trailing whitespace on each line
        lines = [line.strip() for line in content.split('\n')]
        return '\n'.join(lines).strip()

    return None

def fetch_problem(problem_num):
    """Fetch a single problem's LaTeX statement."""
    url = f"{BASE_URL}{problem_num}"
    try:
        response = requests.get(url, timeout=30)
        response.raise_for_status()
        return response.text
    except Exception as e:
        print(f"Error fetching problem {problem_num}: {e}")
        return None

def save_latex(problem_num, content):
    """Save LaTeX content to file."""
    dir_path = BASE_DIR / f"problem_{problem_num:04d}"
    dir_path.mkdir(parents=True, exist_ok=True)

    file_path = dir_path / "statement.tex"
    file_path.write_text(content)
    return True

def main():
    success_count = 0
    fail_count = 0
    empty_count = 0

    for i in range(241, 501):
        print(f"Fetching problem {i}...", end=" ")

        # Fetch HTML
        html = fetch_problem(i)

        if html is None:
            fail_count += 1
            continue

        # Extract LaTeX content
        content = extract_latex_content(html)

        if content is None or not content.strip():
            print("EMPTY")
            empty_count += 1
            # Save empty file to track
            save_latex(i, "")
            continue

        # Save to file
        save_latex(i, content)
        print("OK")
        success_count += 1

        # Small delay to avoid overwhelming the server
        time.sleep(0.1)

    print("\n" + "="*50)
    print(f"Successful fetches: {success_count}")
    print(f"Empty content: {empty_count}")
    print(f"Failed fetches: {fail_count}")
    print(f"Total processed: {success_count + empty_count + fail_count}")

if __name__ == "__main__":
    main()
