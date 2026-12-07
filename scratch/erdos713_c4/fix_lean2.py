from pathlib import Path
p = Path(r"scratch\erdos713_c4\JoinBook.lean")
s = p.read_text(encoding="utf-8")
s = s.replace("""end Erdos713Join

#print axioms Erdos713Join.join_count
#print axioms Erdos713Join.matchP_injective
#print axioms Erdos713Join.matchP_edge

/-- **F-specific join count.**""", """/-- **F-specific join count.**""")
s = s.replace("""  simpa using h

#print axioms Erdos713Join.join_book_card""", """  simpa using h

end Erdos713Join

#print axioms Erdos713Join.join_count
#print axioms Erdos713Join.matchP_injective
#print axioms Erdos713Join.matchP_edge
#print axioms Erdos713Join.join_book_card""")
p.write_text(s, encoding="utf-8")
print("ok")
