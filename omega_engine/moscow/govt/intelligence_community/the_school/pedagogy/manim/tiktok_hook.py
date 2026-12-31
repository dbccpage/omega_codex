"""
TikTok/YouTube Shorts Hook - Triangle Rigidity
Vertical format (9:16), 60 seconds max
"""

from manim import *

# Configure for vertical (9:16) format
config.pixel_width = 1080
config.pixel_height = 1920
config.frame_width = 9
config.frame_height = 16


class TriangleHook(Scene):
    """
    60-second vertical video for TikTok/YouTube Shorts

    Structure:
    - 0-3s: Hook - "This shape can't move"
    - 3-15s: Square wobbles, triangle locked
    - 15-30s: DOF = N - 3 formula reveal
    - 30-45s: Real world examples flash
    - 45-60s: CTA
    """

    def construct(self):
        # Colors
        SQUARE_COLOR = RED_C
        TRIANGLE_COLOR = BLUE_C

        # ===== HOOK (0-3 seconds) =====
        hook_text = Text(
            "This shape\nCAN'T move",
            font_size=72,
            font="Arial",
            weight=BOLD,
        ).move_to(UP * 4)

        # Start with triangle already visible
        triangle = RegularPolygon(n=3, color=TRIANGLE_COLOR, fill_opacity=0.7)
        triangle.scale(2.5).move_to(DOWN * 1)

        self.play(
            FadeIn(triangle, scale=0.5),
            Write(hook_text),
            run_time=1.5
        )
        self.wait(1.5)

        # ===== COMPARISON (3-15 seconds) =====
        self.play(FadeOut(hook_text), run_time=0.5)

        # Move triangle to right side
        self.play(triangle.animate.scale(0.6).move_to(RIGHT * 2 + DOWN * 1), run_time=0.5)

        # Create square on left
        square = Square(color=SQUARE_COLOR, fill_opacity=0.7)
        square.scale(1.5).move_to(LEFT * 2 + DOWN * 1)

        # Labels
        square_label = Text("SQUARE", font_size=36, color=SQUARE_COLOR).next_to(square, UP, buff=0.5)
        triangle_label = Text("TRIANGLE", font_size=36, color=TRIANGLE_COLOR).next_to(triangle, UP, buff=0.5)

        self.play(
            FadeIn(square, scale=0.5),
            Write(square_label),
            Write(triangle_label),
            run_time=1
        )

        # Show square wobbling vs triangle locked
        wobble_text = Text("WOBBLES", font_size=48, color=SQUARE_COLOR).move_to(UP * 5)
        locked_text = Text("LOCKED", font_size=48, color=TRIANGLE_COLOR).move_to(UP * 5)

        self.play(Write(wobble_text), run_time=0.5)

        # Wobble the square multiple times
        for _ in range(3):
            # Shear right
            sheared_square = Polygon(
                [-1.5 + 0.4, -1.5, 0],
                [1.5 + 0.4, -1.5, 0],
                [1.5 - 0.4, 1.5, 0],
                [-1.5 - 0.4, 1.5, 0],
                color=SQUARE_COLOR,
                fill_opacity=0.7
            ).move_to(LEFT * 2 + DOWN * 1)

            self.play(Transform(square, sheared_square), run_time=0.4)

            # Shear left
            sheared_square2 = Polygon(
                [-1.5 - 0.4, -1.5, 0],
                [1.5 - 0.4, -1.5, 0],
                [1.5 + 0.4, 1.5, 0],
                [-1.5 + 0.4, 1.5, 0],
                color=SQUARE_COLOR,
                fill_opacity=0.7
            ).move_to(LEFT * 2 + DOWN * 1)

            self.play(Transform(square, sheared_square2), run_time=0.4)

        # Reset square and show locked text
        original_square = Square(color=SQUARE_COLOR, fill_opacity=0.7)
        original_square.scale(1.5).move_to(LEFT * 2 + DOWN * 1)

        self.play(
            Transform(square, original_square),
            ReplacementTransform(wobble_text, locked_text),
            run_time=0.5
        )

        # Try to move triangle - it resists
        self.play(
            triangle.animate.set_color(GREEN),
            Flash(triangle, color=GREEN, flash_radius=2),
            run_time=1
        )
        self.play(triangle.animate.set_color(TRIANGLE_COLOR), run_time=0.3)

        self.wait(0.5)

        # ===== FORMULA REVEAL (15-30 seconds) =====
        self.play(
            FadeOut(square), FadeOut(square_label),
            FadeOut(triangle), FadeOut(triangle_label),
            FadeOut(locked_text),
            run_time=0.5
        )

        # Show the formula
        formula_title = Text("The Math:", font_size=48).move_to(UP * 5)
        formula = Text("DOF = N - 3", font_size=64, weight=BOLD).move_to(UP * 2)

        self.play(Write(formula_title), run_time=0.5)
        self.play(Write(formula), run_time=1)

        # Show examples
        examples = VGroup(
            Text("Square: 4 - 3 = 1", font_size=40, color=SQUARE_COLOR),
            Text("Pentagon: 5 - 3 = 2", font_size=40, color=ORANGE),
            Text("Triangle: 3 - 3 = 0", font_size=40, color=TRIANGLE_COLOR),
        ).arrange(DOWN, buff=0.5).move_to(DOWN * 2)

        for ex in examples:
            self.play(Write(ex), run_time=0.8)

        # Highlight triangle result
        box = SurroundingRectangle(examples[2], color=GREEN, buff=0.2)
        zero_text = Text("ZERO freedom!", font_size=42, color=GREEN).next_to(box, DOWN, buff=0.3)

        self.play(Create(box), Write(zero_text), run_time=1)
        self.wait(1)

        # ===== REAL WORLD (30-45 seconds) =====
        self.play(
            FadeOut(formula_title), FadeOut(formula),
            FadeOut(examples), FadeOut(box), FadeOut(zero_text),
            run_time=0.5
        )

        real_world_title = Text("That's why:", font_size=48).move_to(UP * 6)
        self.play(Write(real_world_title), run_time=0.5)

        # Bridge truss visualization
        bridge_text = Text("Bridges use triangles", font_size=42).move_to(UP * 4)

        # Simple truss
        truss = VGroup()
        # Bottom beam
        truss.add(Line(LEFT * 3 + DOWN * 2, RIGHT * 3 + DOWN * 2, color=GRAY))
        # Top points and triangles
        for i in range(-2, 3):
            x = i * 1.5
            truss.add(Line([x, -2, 0], [x + 0.75, 0, 0], color=TRIANGLE_COLOR))
            truss.add(Line([x + 0.75, 0, 0], [x + 1.5, -2, 0], color=TRIANGLE_COLOR))
        # Top beam
        truss.add(Line(LEFT * 2.25, RIGHT * 2.25, color=GRAY))

        truss.move_to(ORIGIN)

        self.play(Write(bridge_text), run_time=0.5)
        self.play(Create(truss), run_time=1.5)
        self.wait(1)

        # Spacetime mention
        self.play(FadeOut(bridge_text), FadeOut(truss), run_time=0.5)

        spacetime_text = Text("Even spacetime\nis made of triangles", font_size=42, line_spacing=1.2).move_to(UP * 3)

        # Triangulated mesh
        mesh = VGroup()
        for row in range(-2, 3):
            for col in range(-3, 4):
                x = col * 1.2
                y = row * 1.0 + DOWN * 2
                # Add offset for odd rows
                if row % 2 == 1:
                    x += 0.6

                # Create small triangle
                tri = RegularPolygon(n=3, color=BLUE_C, stroke_width=1)
                tri.scale(0.5).move_to([x, y[1], 0])
                mesh.add(tri)

        mesh.move_to(DOWN * 2)

        self.play(Write(spacetime_text), run_time=0.8)
        self.play(Create(mesh), run_time=1.5)
        self.wait(1)

        # ===== CTA (45-60 seconds) =====
        self.play(
            FadeOut(real_world_title), FadeOut(spacetime_text), FadeOut(mesh),
            run_time=0.5
        )

        # Final message
        final_text = VGroup(
            Text("The triangle is", font_size=48),
            Text("THE SHAPE", font_size=72, color=TRIANGLE_COLOR, weight=BOLD),
            Text("of reality", font_size=48),
        ).arrange(DOWN, buff=0.3).move_to(UP * 2)

        self.play(Write(final_text), run_time=1.5)

        # CTA
        cta = VGroup(
            Text("Follow for more", font_size=42),
            Text("math that matters", font_size=42, color=TRIANGLE_COLOR),
        ).arrange(DOWN, buff=0.2).move_to(DOWN * 4)

        self.play(Write(cta), run_time=1)

        # Final triangle animation
        final_triangle = RegularPolygon(n=3, color=TRIANGLE_COLOR, fill_opacity=0.8)
        final_triangle.scale(1.5).move_to(DOWN * 1)

        self.play(
            FadeIn(final_triangle, scale=0.5),
            Flash(final_triangle, color=TRIANGLE_COLOR, flash_radius=2.5),
            run_time=1
        )

        self.wait(2)
