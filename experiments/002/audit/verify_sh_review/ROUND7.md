# Report of the reviewer: correction of `lean/verify.sh`, seventh round (9 December 2026)

The reviewer's answer after reading the corrections of the descriptions made after its sixth report, `ROUND6.md` and the record of the clone. `AUDIT.md` is the source of `../../audit.html`; `AUDIT_draft_round6.md` (the draft of `AUDIT.md` that it read in the sixth round), the page source (the source of `index.html`, to which its line number refers) and the dry build it read are not published. The scratch files it names are published under the names given in the header of `ROUND6.md`. Where the report names the two at signs that mark the placeholders of the drafts, they were written as [two at signs] (twice), and the report's title was made a second-level heading; nothing else was edited. What was done about each finding is listed in `../../audit.html`, section 6.

## Seventh round: reading of the corrections after the sixth report (experiment 002, `lean/verify.sh`), 9 December 2026

Paths are relative to the experiment's source directory (published as `experiments/002/`).

## Result

Two errors; everything else is accurate.

**Error 1: `ABOUT.md`, last paragraph.** The sentence "Nothing else was edited" is now false for `ROUND6.md`. In that file the at signs were written as [two at signs], and the list of edits before that sentence does not cover this. `ROUND6.md`'s own header declares the edit; `ABOUT.md` should too, for example: "…, and in `ROUND6.md` the two at signs that mark the placeholders as [two at signs]."

**Error 2: page source, line 110, the new sentence "In its last readings…".** It holds only for the sixth and seventh rounds. §6 and `ABOUT.md` say the reviewer read the corrections three times, so a reader can count the fifth reading as well. That reading found N16 and D17–D21, among them D18, an overstatement on this same page, so "without new errors, apart from one omission in this page" does not hold for it. The seventh reading also found points (error 1 and this one).

Suggested text: "In its last two readings the reviewer found the corrections made without new errors, apart from a few inaccuracies in the descriptions, since corrected, and no way to defeat the checks for a run in a fresh clone of the published repository."

## Checked and accurate

**`ROUND6.md`.** It differs from my sixth report only by the declared edits:
- the header, and the title as a second-level heading;
- the local path in report line 3 and the one in line 119;
- [two at signs] written as [two at signs] in line 101;
- a final line feed.

The header's claims hold:
- **File mapping:** all five published files are byte-identical to the scratch files I read (`verify_fresh7.log`, `verify_fresh7_time.txt`, `fresh7_clone.txt`, `test_new6.log`, `test_prev6.log`).
- **Line numbers:** they refer to the published programs (bda3e9a9 and b6d85553), to the page source, and, for `ROUND3.md` and `ROUND5.md`, to the reports without their headers.

**`lean/logs/verify_fresh_checkout_2026-12-09_clone.txt`.** It is byte-identical to `fresh7_clone.txt`. §6 describes it correctly: the date in it is the date of commit 3ea45f8 (author and committer date in that clone), and it lists the changed and added files and the six program hashes, bda3e9a9 among them.

**`AUDIT.md` §6.** The changes against `AUDIT_draft_round6.md` are accurate:
- the Limits intro, including the account clause and the container sentence;
- row N16;
- the record of the clone;
- the review paragraph;
- the sixth-round paragraph and table.

**`NOTES.md`, Reproduce.** Accurate.

**Page source, line 110 (other changes).** The D22 text is accurate: compared with the version of 8 December, `offline_clean_rebuild.sh` changed only in comment lines 5 and 7–8 and in its Python command. The sentence naming the further limits is accurate.

**`ABOUT.md` (other changes).** The intro and the ROUND6 entry are accurate.

**Programs.** Unchanged (bda3e9a9, b6d85553, 038dbaac, 79b87a56, 423f8fc2, fa64c921).

**Dry build.**
- All 111 entries of `SHA256SUMS` check.
- The clone record is listed and linked.
- No [two at signs], local path or user name appears in any file.
- The tables of §6 render as tables, and the placeholders show the stand-in text.

## Sentences for the placeholders

**REVIEW7** (AUDIT §6, "*Seventh round.* …"):

It then read the corrections of the descriptions made after its sixth report, `ROUND6.md` and the new record of the clone, and found them accurate apart from two points, the scope of the experiment page's summary of its last readings and the description of the edits in `ABOUT.md`, which did not cover the at signs written as [two at signs] in `ROUND6.md`; it found `ROUND6.md` different from its report only by the declared edits and the record of the clone identical to the file it had read.

**ROUND7** (ABOUT, "- `ROUND7.md`: …"):

its reading of the corrections of the descriptions made after its sixth report: it found them accurate apart from two points (the scope of the summary of its last readings on the experiment page, and this description's account of the edits, which did not cover the at signs in `ROUND6.md`), and `ROUND6.md` different from its report only by the declared edits.
