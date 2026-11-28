# Before modifying proofs

* Read the Kopis specification in `kopis-spec.md`

# When modifying proofs

* Do NOT modify `TopLevelTheoremsSerial.lean` unless it's absolutely necessary, or you were explicitly asked to. And if you do modify it, highlight it in your summary to your human.
* Ditto for `AxiomCheck.lean`

# When modifying `TopLevelTheoremsSerial.lean` or `AxiomCheck.lean`

* Modify as few things as possible
* If you must write prose, write it using the style of the rest of the file
* Keep all proofs to one line, moving proof bodies into other files as needed. You may use multiple lines if you need to express match arms.
