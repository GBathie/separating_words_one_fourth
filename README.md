# Separating words with $n^{1/4+o(1)}$ states.

This README is humain-written. The rest of the repo is AI-authored.

## Background

I've been fascinated by the Separating Words problem for a long time.
I've also been frustrated by the recent announcements by OpenAI and Anthropic: they've solved a lot of open math/CS problem using LLMs, but every time I tried using AI to solve a research problem, I got no luck.
I recently got access to ChatGPT Astra 6.2, and tried again, asking it to make progress on the Separating Words problem. 

The state of the art on this problem is an upper bound of $O(n^{1/3}(\log n)^7)$ states, by Z. Chase in 2021.

I started quite simply:
> Let's make improvements on the separating words problem. For example, can we get O(n^(1/3-eps)) states? Start with a literature search, make a plan. My recent paper can be a good starting point for reference (the half-adversarial case, not necesarily for the techniques).


It came back claiming that it had found no improvement. Frustrating. In my frustration, I told it
> You task is to find that improvement. Get to work, do not stop until you have either an improvement, or a matching lower bound.

It came back telling me that it had improved the upper bound from $O(n^{1/3} (\log n)^7)$ to $O(n^{1/3} (\log n)^2)$. Great, but not what I was looking for.

I countered with
> You task is now to find an improvement in the exponent: find c < 1/3. Get to work, do not stop until you have either an improvement, or a matching lower bound.

Then, it decided to use the `/goal` command, which I did not know about. This command asks it to attack a problem and not stop until its solved.
I went to sleep, and, to my surprise, when I came back the next day, it had found an upper bound of $n^{2/7}$ states (ignoring logarithmic factors), by improving the construction of Chase with new ideas.
So I gave it a new `/goal`, this time with $c < 2/7$. It found $3/11$, I asked again, it found $4/15$.

Then I asked it to step back, and push this idea to the limit, and it gave $c = 1/4$. 

I asked it to formalize the result in Lean 4, and to write a LaTeX document that explains the proof (and asked it 10 times to clarify the proof, structure it, and add figures). The Lean statement of the theorem (in `SeparatingWords/Quarter/Statement.lean`) is short and easy to understand.
The high-level argument in the tex document is compelling, so I am confident that the theorem is correct. I haven't checked the dirty details, though.

## Content

This repository contains an AI-written pdf note that tries to explain the proof, and a Lean 4.36 formalization of the theorem.
The statement of the main theorem along with the necessary definitions are in `SeparatingWords/Quarter/Statement.lean`. 
The theorem is proved in `SeparatingWords/Quarter/Theorem.lean`.