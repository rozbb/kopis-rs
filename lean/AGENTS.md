# Before modifying proofs

* Read the Kopis specification in `Kopis-<commit>.lean`, copied from C2SP

# When modifying proofs

* Do NOT modify `ForHumans/TopLevelTheoremsSerial.lean` unless it's absolutely necessary, or you were explicitly asked to. And if you do modify it, highlight it in your summary to your human.
* Ditto for `ForHumans/AxiomCheck.lean`

# When modifying `ForHumans/TopLevelTheoremsSerial.lean` or `ForHumans/AxiomCheck.lean`

* Modify as few things as possible
* If you must write prose, write it using the style of the rest of the file
* Keep all proofs to one line, moving proof bodies into other files as needed. You may use multiple lines if you need to express match arms.
