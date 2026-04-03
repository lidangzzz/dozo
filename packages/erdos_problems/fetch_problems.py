#!/usr/bin/env python3
"""Fetch LaTeX statements for Erdős problems 501-800."""

import os
import time
import requests
from bs4 import BeautifulSoup

BASE_URL = "https://www.erdosproblems.com/latex/{}"
OUTPUT_DIR = "/Users/xinranwang/Documents/GitHub/agent_test/container/erdos_problems/problems"

def extract_content(html):
    """Extract main content from the LaTeX page."""
    soup = BeautifulSoup(html, 'html.parser')

    # Remove navigation, header, links, images, scripts, styles
    for tag in soup.find_all(['nav', 'header', 'a', 'img', 'script', 'style']):
        tag.decompose()

    # Get text content
    text = soup.get_text(separator='\n')

    # Clean up whitespace
    lines = [line.strip() for line in text.split('\n') if line.strip()]
    return '\n\n'.join(lines)

def fetch_problem(num, session):
    """Fetch a single problem and save it."""
    url = BASE_URL.format(num)

    try:
        response = session.get(url, timeout=30)
        response.raise_for_status()

        content = extract_content(response.text)

        # Create directory if needed
        problem_dir = os.path.join(OUTPUT_DIR, f"problem_{num:04d}")
        os.makedirs(problem_dir, exist_ok=True)

        # Save to file
        output_file = os.path.join(problem_dir, "statement.tex")
        with open(output_file, 'w', encoding='utf-8') as f:
            f.write(content)

        return True, None
    except Exception as e:
        return False, str(e)

def main():
    session = requests.Session()
    session.headers.update({
        'User-Agent': 'Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36'
    })

    success_count = 0
    fail_count = 0
    failed_problems = []

    total = 800 - 501 + 1

    for i in range(501, 801):
        success, error = fetch_problem(i, session)

        if success:
            success_count += 1
        else:
            fail_count += 1
            failed_problems.append((i, error))

        # Progress update
        if (i - 500) % 50 == 0:
            print(f"Progress: {i - 500}/{total} - Success: {success_count}, Failed: {fail_count}")

        # Brief delay between requests
        time.sleep(0.1)

    print(f"\n=== Final Results ===")
    print(f"Total: {total}")
    print(f"Successful: {success_count}")
    print(f"Failed: {fail_count}")

    if failed_problems:
        print("\nFailed problems:")
        for num, err in failed_problems[:10]:
            print(f"  {num}: {err[:80]}...")
        if len(failed_problems) > 10:
            print(f"  ... and {len(failed_problems) - 10} more")

if __name__ == "__main__":
    main()
