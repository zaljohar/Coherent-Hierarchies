"""Browser smoke test of the interactive site (Chromium via Playwright)."""
import sys
from pathlib import Path
from playwright.sync_api import sync_playwright

url = sys.argv[1] if len(sys.argv) > 1 else Path("site/index.html").resolve().as_uri()
with sync_playwright() as p:
    browser = p.chromium.launch(executable_path=sys.argv[2] if len(sys.argv)>2 else None, args=["--no-sandbox"])
    page = browser.new_page(viewport={"width":1440,"height":900})
    errors = []
    page.on("pageerror", lambda err: errors.append(str(err)))
    page.goto(url)
    page.locator("#canvas svg .node").first.wait_for(timeout=90000)
    assert page.locator("#canvas svg .node").count() >= 5
    assert "Boffa" in page.locator("#result").inner_text()
    assert "auditO7" in page.locator("#details h1").inner_text()
    page.locator("#plus").click()
    assert page.locator("#fit").inner_text() != "100%"
    page.locator("#fit").click()
    assert page.locator("#fit").inner_text() == "100%"
    page.locator('nav button[data-mode="foundation"]').click()
    page.wait_for_function("location.hash.startsWith('#foundation') && document.querySelector('#context').textContent.includes('shortest')")
    assert page.locator("#canvas .node").count() > 5
    page.locator('nav button[data-mode="deps"]').click()
    page.wait_for_function("document.querySelector('#context').textContent.includes('dependencies')")
    page.locator('nav button[data-mode="users"]').click()
    page.wait_for_function("location.hash.startsWith('#users')")
    page.locator("#search").fill("coherent_ordinal_finite")
    page.locator("#results button").first.click()
    page.wait_for_function("document.querySelector('#details h1').textContent.includes('coherent_ordinal_finite')")
    assert page.locator("#details pre").count() > 0
    page.locator("#audit").click()
    assert "Proof audit" in page.locator("#modal").inner_text()
    page.locator("#close").click()
    page.locator('nav button[data-mode="overview"]').click()
    page.wait_for_function("document.querySelector('#details h1').textContent.includes('auditO7')")
    if errors:
        raise AssertionError(errors)
    browser.close()
print("PASS interactive overview, fit/zoom, foundation paths, dependencies, reverse view, search, exact Lean type, audit dialog")
