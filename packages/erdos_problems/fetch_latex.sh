#!/bin/bash

# Script to fetch LaTeX statements for Erdos problems 241-500

BASE_DIR="/Users/xinranwang/Documents/GitHub/agent_test/container/erdos_problems/problems"
SUCCESS_COUNT=0
FAIL_COUNT=0

for i in $(seq 241 500); do
    DIR="$BASE_DIR/problem_$(printf '%04d' $i)"
    FILE="$DIR/statement.tex"
    URL="https://www.erdosproblems.com/latex/$i"

    # Create directory if it doesn't exist
    mkdir -p "$DIR"

    # Fetch the page and extract LaTeX content
    HTML=$(curl -s "$URL")

    if [ -z "$HTML" ]; then
        echo "Failed to fetch problem $i"
        ((FAIL_COUNT++))
        continue
    fi

    # Extract the problem-text div content
    # Use sed to extract the content between <div id="content" ...> and </div>
    CONTENT=$(echo "$HTML" | grep -A 1000 '<div id="content"' | grep -B 1000 '</div>' | head -n -1 | tail -n +2 | sed 's/^[ \t]*//')

    # If we got content, save it
    if [ -n "$CONTENT" ]; then
        echo "$CONTENT" > "$FILE"
        echo "Successfully saved problem $i"
        ((SUCCESS_COUNT++))
    else
        echo "No content for problem $i"
        ((FAIL_COUNT++))
    fi

    # Small delay to avoid overwhelming the server
    sleep 0.1
done

echo ""
echo "===== Summary ====="
echo "Successful fetches: $SUCCESS_COUNT"
echo "Failed fetches: $FAIL_COUNT"
