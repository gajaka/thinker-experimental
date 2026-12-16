"""Capture a paper's text without supplying research questions or a contract."""
import hashlib
import json
from pathlib import Path


def sha(data):
    return hashlib.sha256(data).hexdigest()


def capture(path, run, max_chars=120000, *, citation_mode='quotes'):
    if citation_mode not in ('quotes', 'spans'):
        raise ValueError('Unknown citation mode')
    path, run = Path(path).resolve(), Path(run)
    data = path.read_bytes()
    if len(data) > 25 * 1024 * 1024:
        raise ValueError('Paper exceeds the 25 MiB input limit')
    suffix = path.suffix.lower()
    if suffix == '.pdf':
        try:
            import pymupdf
        except ImportError:
            raise ValueError('PDF input requires PyMuPDF in the Python environment')
        with pymupdf.open(stream=data, filetype='pdf') as doc:
            if doc.needs_pass or len(doc) > 100:
                raise ValueError('Encrypted or >100-page PDF is outside this entrypoint')
            pages = [page.get_text('text', sort=False) for page in doc]
        method = 'PyMuPDF text extraction in PDF content order; no OCR or figure reading'
    elif suffix in ('.txt', '.md'):
        pages = [data.decode('utf-8')]
        method = 'UTF-8 text; one logical page'
    else:
        raise ValueError('Paper input must be PDF, UTF-8 TXT or Markdown')
    if not pages or any(not p.strip() for p in pages):
        raise ValueError('Empty/textless page: use an accessible text export; no silent skipping')
    if sum(map(len, pages)) > max_chars:
        raise ValueError('Extracted text exceeds the full-text budget; no silent truncation')
    segments = []
    for page_no, page in enumerate(pages, 1):
        start = 0
        while start < len(page):
            end = min(len(page), start + 5000)
            if end < len(page):
                cut = page.rfind('\n', start + 2500, end)
                if cut >= 0:
                    end = cut + 1
            segments.append(dict(id='P%d-S%d' % (page_no, len(segments) + 1),
                                 page=page_no, start=start, end=end, text=page[start:end]))
            start = end
    out = run / 'artifacts/paper'
    out.mkdir(parents=True, exist_ok=False)
    (out / ('original' + suffix)).write_bytes(data)
    record = dict(schema_version=1, original_name=path.name, original_sha256=sha(data),
                  original_path='artifacts/paper/original' + suffix, extraction=method,
                  page_count=len(pages), character_count=sum(map(len, pages)),
                  coverage='All extracted text supplied; figures, layout and equation fidelity unverified.',
                  pages=pages, segments=segments)
    if citation_mode == 'spans':
        record.update(schema_version=2, citation_mode='spans', spans=make_spans(record))
    (out / 'source.json').write_text(json.dumps(record, ensure_ascii=False, indent=2) + '\n')
    return record


def anchor(source, citation):
    """Exact quote check and unambiguous, reproducible source coordinates."""
    if 'span_id' in citation:
        if set(citation) != {'span_id'}:
            raise ValueError('A span reference must contain only span_id')
        return span_anchor(source, citation['span_id'])
    segments = {s['id']: s for s in source['segments']}
    if citation['segment_id'] not in segments:
        raise ValueError('Unknown source segment: ' + citation['segment_id'])
    s, quote = segments[citation['segment_id']], citation['quote']
    if len(quote.strip()) < 12 or s['text'].count(quote) != 1:
        raise ValueError('Quote must occur exactly once in its segment (>=12 characters): ' + repr(quote))
    start = s['start'] + s['text'].index(quote)
    return dict(segment_id=s['id'], page=s['page'], start=start, end=start + len(quote),
                quote=quote, original_sha256=source['original_sha256'])


def make_spans(source, max_chars=600):
    """Partition all source text; IDs name coordinates, never generated quotations.

    Newline boundaries preserve PDF hyphenation and mathematical characters.
    Repeated passages remain distinguishable by their source coordinates.
    """
    if max_chars < 80:
        raise ValueError('Span budget must be at least 80 characters')
    spans = []
    for segment in source['segments']:
        text, start = segment['text'], 0
        while start < len(text):
            end = min(start + max_chars, len(text))
            if end < len(text):
                cut = text.rfind('\n', start + 80, end)
                if cut >= 0:
                    end = cut + 1
                if len(text) - end < 80:
                    end = len(text)
            quote = text[start:end]
            spans.append(dict(id='P%d-T%03d' % (segment['page'], len(spans) + 1),
                              segment_id=segment['id'], page=segment['page'],
                              start=segment['start'] + start, end=segment['start'] + end,
                              text=quote, text_sha256=sha(quote.encode('utf-8'))))
            start = end
    return spans


def span_anchor(source, ident):
    spans = source.get('spans', [])
    if len({s['id'] for s in spans}) != len(spans):
        raise ValueError('Duplicate source span IDs')
    matches = [s for s in spans if s['id'] == ident]
    if len(matches) != 1:
        raise ValueError('Unknown source span: ' + str(ident))
    s = matches[0]
    segments = {segment['id']: segment for segment in source['segments']}
    segment = segments.get(s['segment_id'])
    if (segment is None or s['page'] != segment['page'] or
        not segment['start'] <= s['start'] < s['end'] <= segment['end']):
        raise ValueError('Invalid source span coordinates')
    quote = source['pages'][s['page']-1][s['start']:s['end']]
    relative = segment['text'][s['start']-segment['start']:s['end']-segment['start']]
    if quote != s['text'] or quote != relative or sha(quote.encode('utf-8')) != s['text_sha256']:
        raise ValueError('Source span text/hash mismatch')
    return dict(span_id=ident, segment_id=s['segment_id'], page=s['page'],
                start=s['start'], end=s['end'], quote=quote,
                original_sha256=source['original_sha256'])
