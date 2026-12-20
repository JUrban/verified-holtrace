"""Print the session chart as self-contained SVG, using the public totals."""
from collections import Counter
import json

from audit import HERE, START, STOP, boundaries, price


def chart(data):
    hours = (STOP - START).total_seconds() / 3600
    points = [(0, 0)]
    running = Counter()
    hourly = data['hourly']
    for i, row in enumerate(zip(*hourly.values(), strict=True)):
        tokens = dict(zip(hourly, row))
        tokens['total_tokens'] = tokens['input_tokens'] + tokens['output_tokens']
        running.update(tokens)
        points.append((min(i + 1, hours), float(price(running))))

    # Direct labels use the measured token totals at these commit times.
    labels = {'e622a00': ('Ten rules', -57, 'end'),
              '1c0e731': ('Pinned Fermat runs', -49, 'end'),
              '5dc214a': ('Release checker', 47, 'start'),
              'd16acd1': ('Shorter proof', -33, 'end'),
              'b09e488': ('Two machine proofs', 56, 'end')}
    ends = boundaries()
    marks = []
    running.clear()
    for key, row in data['windows'].items():
        running.update(row)
        if key in labels:
            point = ((ends[key] - START).total_seconds() / 3600, float(price(running)))
            points.append(point)
            marks.append((*point, *labels[key]))

    def x(h):
        return 84 + 13.5 * h

    def y(usd):
        return 379 - usd * .22

    svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="1000" height="445" viewBox="0 0 1000 445">',
           '<title>Estimated cumulative token cost at Standard rates, 17–20 December 2026</title>',
           '<rect width="1000" height="445" fill="#fafbfc"/>',
           '<g font-family="DejaVu Sans, sans-serif" font-size="16" fill="#42576b">']
    for cost in range(0, 1501, 300):
        yy = y(cost)
        svg.append(f'<path d="M84 {yy} H948" stroke="#d7dee4"/>')
        svg.append(f'<text x="71" y="{yy+6}" text-anchor="end">${cost:,}</text>')
    for hour in range(0, 65, 8):
        svg.append(f'<text x="{x(hour)}" y="406" text-anchor="middle">{hour}</text>')
    svg.append('<text x="516" y="434" text-anchor="middle">Hours since the first task started</text>')
    line = ' '.join(f'{x(h):.1f},{y(c):.1f}' for h,c in sorted(points))
    svg.append(f'<polyline points="{line}" fill="none" stroke="#08796c" stroke-width="4"/>')
    for hour, cost, label, dy, anchor in marks:
        xx, yy = round(x(hour), 1), round(y(cost), 1)
        pos = xx + (11 if anchor == 'start' else -11)
        top = yy + dy
        leader = dy + 17 if dy < 0 else dy - 14
        svg.append(f'<path d="M{xx} {yy} v{leader}" stroke="#587483"/>')
        svg.append(f'<circle cx="{xx}" cy="{yy}" r="6" fill="#08796c" stroke="white" stroke-width="2"/>')
        svg.append(f'<text x="{pos}" y="{top}" text-anchor="{anchor}" fill="#17344a" font-weight="bold">{label}</text>')
        svg.append(f'<text x="{pos}" y="{top+21}" text-anchor="{anchor}">${cost:,.0f}</text>')
    svg.append(f'<text x="948" y="66" text-anchor="end" font-weight="bold" fill="#08796c">${price(running):,.2f}</text>')
    svg.append('</g></svg>')
    return '\n'.join(svg)


if __name__ == '__main__':
    print(chart(json.loads((HERE / 'session.json').read_text())))
