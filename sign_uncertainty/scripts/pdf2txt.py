import sys
try:
    import fitz
    doc = fitz.open(sys.argv[1])
    out = open(sys.argv[2], 'w')
    for i, p in enumerate(doc):
        out.write(f"\n=====PAGE {i+1}=====\n")
        out.write(p.get_text())
    out.close()
    print("fitz ok", len(doc))
except ImportError:
    from pypdf import PdfReader
    r = PdfReader(sys.argv[1])
    out = open(sys.argv[2], 'w')
    for i, p in enumerate(r.pages):
        out.write(f"\n=====PAGE {i+1}=====\n")
        out.write(p.extract_text() or '')
    out.close()
    print("pypdf ok", len(r.pages))
