# Binoculars AI-text check for the federated-dp-vql manuscript.
#
# Where to run: Kaggle notebook, Accelerator "GPU T4 x2" (Internet ON).
# The default Binoculars pair is Falcon-7B + Falcon-7B-Instruct (fp16,
# ~28 GB total), which needs both T4s; the fixed threshold 0.901 was
# calibrated on that pair.
#
# Output: binoculars_scores.csv (one row per ~250-word passage).
#
# Caveat: detectors are unreliable on heavily edited scientific text with
# formulas; read the scores as a ranking of passages, not a verdict.

# %% install (start a fresh Kaggle notebook with these in the first cell)
# !pip install -q git+https://github.com/ahans30/Binoculars.git

# %% fetch the passages committed in the repository
import urllib.request

URL = ("https://raw.githubusercontent.com/sarfaraj8927/federated-dp-vql/"
       "main/analysis/manuscript_prose.txt")
text = urllib.request.urlopen(URL).read().decode("utf-8")
chunks = [c.strip() for c in text.split("\n\n") if c.strip()]
print(len(chunks), "passages,", sum(len(c.split()) for c in chunks), "words")

# %% score
from binoculars import Binoculars

bino = Binoculars()
scores = bino.compute_score(chunks)
labels = bino.predict(chunks)

import pandas as pd

df = pd.DataFrame({
    "passage": range(1, len(chunks) + 1),
    "words": [len(c.split()) for c in chunks],
    "score": scores,
    "label": labels,
    "text": chunks,
})
df.to_csv("binoculars_scores.csv", index=False)
print(df["score"].describe())
print("\nmost AI-like:")
print(df.nlargest(8, "score")[["passage", "words", "score", "label"]].to_string(index=False))
print("\nmost human-like:")
print(df.nsmallest(8, "score")[["passage", "words", "score", "label"]].to_string(index=False))

# %% optional: print the most AI-like passages in full for a manual read
# for _, row in df.nlargest(5, "score").iterrows():
#     print("=" * 70)
#     print(row["passage"], row["score"])
#     print(row["text"])
