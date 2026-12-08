# Math Experiments

Public archive of AI-assisted mathematical research experiments.

Website: https://math-experiments.bernhard.im/

The mathematical content was generated primarily by AI. It has not been independently reviewed by a human expert. Correctness and novelty claims remain provisional.

## Structure

```
index.html            homepage
CNAME                 custom domain for GitHub Pages
.nojekyll             serve files as-is, without Jekyll
experiments/NNN/      one directory per experiment
  index.html          experiment page
```

Each experiment directory will hold its paper.pdf, paper.tex, Lean files, source code, data and verification logs once they exist. Experiment pages link only to files that are present; everything else is marked pending.

The site is plain HTML. There is no CSS, JavaScript or build step.

## Adding material to an experiment

1. Add the files to `experiments/NNN/`.
2. Update `experiments/NNN/index.html`: replace "Pending." with relative links to the files, fill in date, reference, abstract and verification status from the actual material, and add an entry to the revision history.
3. Once a paper PDF exists, add Google Scholar metadata to the `<head>` of the experiment page, using only values that appear in the paper:

```html
<meta name="citation_title" content="...">
<meta name="citation_author" content="...">
<meta name="citation_publication_date" content="YYYY/MM/DD">
<meta name="citation_pdf_url" content="https://math-experiments.bernhard.im/experiments/NNN/paper.pdf">
```

`citation_pdf_url` must be an absolute URL. Repeat `citation_author` once per author.

## GitHub Pages configuration

In the repository on GitHub, Settings > Pages:

- Source: Deploy from a branch
- Branch: `main`, folder `/ (root)`
- Custom domain: `math-experiments.bernhard.im` (matches the `CNAME` file)
- Enforce HTTPS: enable once the certificate has been issued

No GitHub Actions workflow is needed.

## DNS configuration

At the DNS provider for `bernhard.im`, add one record:

```
math-experiments.bernhard.im.  CNAME  andebians.github.io.
```

Optionally, verify the domain under GitHub account Settings > Pages > Verified domains, which adds a TXT record of the form `_github-pages-challenge-andebians.bernhard.im`. This prevents other accounts from claiming the subdomain.

Check the record with:

```
dig math-experiments.bernhard.im +short
```
