"""
Threads Extended Video - Triangle Rigidity
Vertical format (9:16), 90-180 seconds
Extended educational content beyond TikTok hook
"""

import numpy as np
from manim import *

# Configure for vertical (9:16) format
config.pixel_width = 1080
config.pixel_height = 1920
config.frame_width = 9
config.frame_height = 16


class ThreadsTriangle(Scene):
    """
    90-180 second vertical video for Threads

    Structure:
    - 0-5s: Hook - "This shape can't move"
    - 5-30s: Square wobbles vs triangle locked
    - 30-60s: DOF = N - 3 formula deep dive
    - 60-90s: Visual proof - why 3 edges lock
    - 90-120s: Real world applications
    - 120-150s: Mind-blowing implications
    - 150-180s: CTA and summary
    """

    def construct(self):
        # Colors
        SQUARE_COLOR = RED_C
        TRIANGLE_COLOR = BLUE_C
        HIGHLIGHT = YELLOW

        # ===== HOOK (0-5 seconds) =====
        hook_text = Text(
            "This shape\nCAN'T move",
            font_size=72,
            font="Arial",
            weight=BOLD,
        ).move_to(UP * 4)

        triangle = RegularPolygon(n=3, color=TRIANGLE_COLOR, fill_opacity=0.7)
        triangle.scale(2.5).move_to(DOWN * 1)

        self.play(
            FadeIn(triangle, scale=0.5),
            Write(hook_text),
            run_time=1.5
        )
        self.wait(1.5)

        # Question mark
        question = Text("Why?", font_size=64, color=HIGHLIGHT).next_to(hook_text, DOWN, buff=0.5)
        self.play(Write(question), run_time=0.8)
        self.wait(1)

        # ===== COMPARISON (5-30 seconds) =====
        self.play(FadeOut(hook_text), FadeOut(question), run_time=0.5)
        self.play(triangle.animate.scale(0.6).move_to(RIGHT * 2 + DOWN * 1), run_time=0.5)

        # Create square on left
        square = Square(color=SQUARE_COLOR, fill_opacity=0.7)
        square.scale(1.5).move_to(LEFT * 2 + DOWN * 1)

        # Labels
        square_label = Text("4 SIDES", font_size=36, color=SQUARE_COLOR).next_to(square, UP, buff=0.5)
        triangle_label = Text("3 SIDES", font_size=36, color=TRIANGLE_COLOR).next_to(triangle, UP, buff=0.5)

        self.play(
            FadeIn(square, scale=0.5),
            Write(square_label),
            Write(triangle_label),
            run_time=1
        )

        # Title for comparison
        compare_title = Text("Watch what happens...", font_size=42).move_to(UP * 5)
        self.play(Write(compare_title), run_time=0.8)
        self.wait(0.5)

        # Show square wobbling multiple times
        wobble_text = Text("WOBBLES!", font_size=56, color=SQUARE_COLOR).move_to(UP * 3)
        self.play(ReplacementTransform(compare_title, wobble_text), run_time=0.5)

        for _ in range(4):
            sheared_right = Polygon(
                [-1.5 + 0.4, -1.5, 0],
                [1.5 + 0.4, -1.5, 0],
                [1.5 - 0.4, 1.5, 0],
                [-1.5 - 0.4, 1.5, 0],
                color=SQUARE_COLOR,
                fill_opacity=0.7
            ).move_to(LEFT * 2 + DOWN * 1)

            self.play(Transform(square, sheared_right), run_time=0.3)

            sheared_left = Polygon(
                [-1.5 - 0.4, -1.5, 0],
                [1.5 - 0.4, -1.5, 0],
                [1.5 + 0.4, 1.5, 0],
                [-1.5 + 0.4, 1.5, 0],
                color=SQUARE_COLOR,
                fill_opacity=0.7
            ).move_to(LEFT * 2 + DOWN * 1)

            self.play(Transform(square, sheared_left), run_time=0.3)

        # Reset square
        original_square = Square(color=SQUARE_COLOR, fill_opacity=0.7)
        original_square.scale(1.5).move_to(LEFT * 2 + DOWN * 1)
        self.play(Transform(square, original_square), run_time=0.3)

        # Show triangle locked
        locked_text = Text("LOCKED SOLID", font_size=56, color=TRIANGLE_COLOR).move_to(UP * 3)
        self.play(ReplacementTransform(wobble_text, locked_text), run_time=0.5)

        # Try to move triangle - it resists with flash effect
        self.play(
            triangle.animate.set_color(GREEN),
            Flash(triangle, color=GREEN, flash_radius=2),
            run_time=1
        )
        self.play(triangle.animate.set_color(TRIANGLE_COLOR), run_time=0.3)

        # Explanation text
        why_text = Text("But why?", font_size=48, color=HIGHLIGHT).move_to(UP * 5)
        self.play(
            ReplacementTransform(locked_text, why_text),
            run_time=0.5
        )
        self.wait(1)

        # ===== DOF FORMULA DEEP DIVE (30-60 seconds) =====
        self.play(
            FadeOut(square), FadeOut(square_label),
            FadeOut(triangle), FadeOut(triangle_label),
            FadeOut(why_text),
            run_time=0.5
        )

        # Introduce concept
        dof_title = Text("DEGREES OF FREEDOM", font_size=48, weight=BOLD).move_to(UP * 6)
        dof_explain = Text(
            "How many ways can a shape\ndeform internally?",
            font_size=36,
            line_spacing=1.2
        ).move_to(UP * 4)

        self.play(Write(dof_title), run_time=0.8)
        self.play(Write(dof_explain), run_time=1)
        self.wait(1)

        # The formula
        formula_title = Text("The Magic Formula:", font_size=42, color=HIGHLIGHT).move_to(UP * 1)
        formula = Text("DOF = N - 3", font_size=72, weight=BOLD).move_to(ORIGIN)
        formula_explain = Text(
            "N = number of edges",
            font_size=32
        ).move_to(DOWN * 1.5)

        self.play(Write(formula_title), run_time=0.5)
        self.play(Write(formula), run_time=1)
        self.play(Write(formula_explain), run_time=0.5)
        self.wait(1)

        # Clear for examples
        self.play(
            FadeOut(dof_title), FadeOut(dof_explain),
            FadeOut(formula_title), FadeOut(formula_explain),
            formula.animate.move_to(UP * 5).scale(0.7),
            run_time=0.8
        )

        # Examples with shapes
        examples_title = Text("Let's test it:", font_size=42).move_to(UP * 3)
        self.play(Write(examples_title), run_time=0.5)

        # Square example
        example_square = Square(color=SQUARE_COLOR, fill_opacity=0.6).scale(1.2).move_to(LEFT * 2 + UP * 0.5)
        square_calc = Text("4 - 3 = 1", font_size=40, color=SQUARE_COLOR).next_to(example_square, DOWN, buff=0.3)
        square_result = Text("CAN wobble!", font_size=32, color=SQUARE_COLOR).next_to(square_calc, DOWN, buff=0.2)

        self.play(Create(example_square), run_time=0.5)
        self.play(Write(square_calc), run_time=0.5)
        self.play(Write(square_result), run_time=0.5)

        # Pentagon example
        example_pent = RegularPolygon(n=5, color=ORANGE, fill_opacity=0.6).scale(1.2).move_to(RIGHT * 2 + UP * 0.5)
        pent_calc = Text("5 - 3 = 2", font_size=40, color=ORANGE).next_to(example_pent, DOWN, buff=0.3)
        pent_result = Text("MORE wobble!", font_size=32, color=ORANGE).next_to(pent_calc, DOWN, buff=0.2)

        self.play(Create(example_pent), run_time=0.5)
        self.play(Write(pent_calc), run_time=0.5)
        self.play(Write(pent_result), run_time=0.5)

        self.wait(0.5)

        # Triangle - the special case
        example_tri = RegularPolygon(n=3, color=TRIANGLE_COLOR, fill_opacity=0.6).scale(1.5).move_to(DOWN * 4)
        tri_calc = Text("3 - 3 = 0", font_size=48, color=TRIANGLE_COLOR, weight=BOLD).next_to(example_tri, UP, buff=0.3)
        tri_result = Text("ZERO freedom!", font_size=40, color=GREEN, weight=BOLD).next_to(example_tri, DOWN, buff=0.3)

        self.play(Create(example_tri), run_time=0.8)
        self.play(Write(tri_calc), run_time=0.5)
        self.play(
            Write(tri_result),
            Flash(example_tri, color=GREEN, flash_radius=2.5),
            run_time=1
        )

        # Highlight the triangle result
        box = SurroundingRectangle(
            VGroup(example_tri, tri_calc, tri_result),
            color=GREEN,
            buff=0.3
        )
        self.play(Create(box), run_time=0.5)
        self.wait(1)

        # ===== VISUAL PROOF (60-90 seconds) =====
        self.play(
            FadeOut(example_square), FadeOut(square_calc), FadeOut(square_result),
            FadeOut(example_pent), FadeOut(pent_calc), FadeOut(pent_result),
            FadeOut(example_tri), FadeOut(tri_calc), FadeOut(tri_result),
            FadeOut(box), FadeOut(examples_title), FadeOut(formula),
            run_time=0.5
        )

        proof_title = Text("Why 3 edges lock everything:", font_size=42, weight=BOLD).move_to(UP * 6)
        self.play(Write(proof_title), run_time=0.8)

        # Two edges
        edge1 = Line(LEFT * 2, ORIGIN, color=BLUE, stroke_width=6)
        edge2 = Line(ORIGIN, RIGHT * 2, color=BLUE, stroke_width=6)
        edges_group = VGroup(edge1, edge2).move_to(UP * 2)

        two_edges_text = Text("Two edges: one point free", font_size=36).move_to(UP * 4)
        self.play(Write(two_edges_text), Create(edges_group), run_time=1)

        # Animate the free point swinging
        for _ in range(2):
            edges_up = VGroup(
                Line(LEFT * 2, ORIGIN, color=BLUE, stroke_width=6),
                Line(ORIGIN, RIGHT * 1.5 + UP * 1.3, color=BLUE, stroke_width=6)
            ).move_to(UP * 2)
            self.play(Transform(edges_group, edges_up), run_time=0.5)

            edges_down = VGroup(
                Line(LEFT * 2, ORIGIN, color=BLUE, stroke_width=6),
                Line(ORIGIN, RIGHT * 1.5 + DOWN * 1.3, color=BLUE, stroke_width=6)
            ).move_to(UP * 2)
            self.play(Transform(edges_group, edges_down), run_time=0.5)

        self.wait(0.5)

        # Third edge closes it
        third_edge_text = Text("Third edge: LOCKS IT", font_size=36, color=GREEN).move_to(DOWN * 1)
        third_edge = Line(
            edges_group[0].get_start(),
            edges_group[1].get_end(),
            color=GREEN,
            stroke_width=6
        )

        self.play(
            Write(third_edge_text),
            Create(third_edge),
            run_time=1
        )
        self.play(Flash(third_edge, color=GREEN), run_time=0.5)

        lock_text = Text("No more movement possible!", font_size=40, weight=BOLD, color=HIGHLIGHT).move_to(DOWN * 3)
        self.play(Write(lock_text), run_time=0.8)
        self.wait(1)

        # ===== REAL WORLD (90-120 seconds) =====
        self.play(
            FadeOut(proof_title), FadeOut(two_edges_text),
            FadeOut(edges_group), FadeOut(third_edge),
            FadeOut(third_edge_text), FadeOut(lock_text),
            run_time=0.5
        )

        real_title = Text("Engineers knew this for centuries:", font_size=40, weight=BOLD).move_to(UP * 6)
        self.play(Write(real_title), run_time=0.8)

        # Bridge truss
        bridge_text = Text("Every bridge uses triangles", font_size=38).move_to(UP * 4)

        truss = VGroup()
        truss.add(Line(LEFT * 3 + DOWN * 1, RIGHT * 3 + DOWN * 1, color=GRAY, stroke_width=4))
        for i in range(-2, 3):
            x = i * 1.5
            truss.add(Line([x, -1, 0], [x + 0.75, 1, 0], color=TRIANGLE_COLOR, stroke_width=3))
            truss.add(Line([x + 0.75, 1, 0], [x + 1.5, -1, 0], color=TRIANGLE_COLOR, stroke_width=3))
        truss.add(Line(LEFT * 2.25 + UP * 1, RIGHT * 2.25 + UP * 1, color=GRAY, stroke_width=4))
        truss.move_to(UP * 1)

        self.play(Write(bridge_text), run_time=0.5)
        self.play(Create(truss), run_time=1.5)
        self.wait(1)

        # Geodesic dome
        self.play(FadeOut(bridge_text), FadeOut(truss), run_time=0.5)

        dome_text = Text("Geodesic domes: pure triangles", font_size=38).move_to(UP * 4)

        # Simple dome representation
        dome = VGroup()
        for i in range(6):
            angle = i * 60 * DEGREES
            next_angle = (i + 1) * 60 * DEGREES
            dome.add(Line(
                2 * np.array([np.cos(angle), np.sin(angle), 0]),
                2 * np.array([np.cos(next_angle), np.sin(next_angle), 0]),
                color=TRIANGLE_COLOR, stroke_width=3
            ))
            dome.add(Line(ORIGIN, 2 * np.array([np.cos(angle), np.sin(angle), 0]),
                          color=TRIANGLE_COLOR, stroke_width=3))
        dome.move_to(UP * 1)

        self.play(Write(dome_text), run_time=0.5)
        self.play(Create(dome), run_time=1.5)
        self.wait(1)

        # ===== MIND-BLOWING IMPLICATIONS (120-150 seconds) =====
        self.play(FadeOut(dome_text), FadeOut(dome), FadeOut(real_title), run_time=0.5)

        mind_title = Text("But here's the mind-blowing part:", font_size=38, weight=BOLD, color=HIGHLIGHT).move_to(UP * 6)
        self.play(Write(mind_title), run_time=0.8)

        spacetime_text = Text(
            "Physicists use triangles\nto compute SPACETIME",
            font_size=42,
            line_spacing=1.3
        ).move_to(UP * 3)
        self.play(Write(spacetime_text), run_time=1.2)

        # Triangulated mesh
        mesh = VGroup()
        for row in range(-2, 3):
            for col in range(-3, 4):
                x = col * 1.0
                y = row * 0.8
                if row % 2 == 1:
                    x += 0.5
                tri = RegularPolygon(n=3, color=BLUE_C, stroke_width=1, fill_opacity=0.3)
                tri.scale(0.4).move_to([x, y - 2, 0])
                mesh.add(tri)

        self.play(Create(mesh), run_time=2)

        regge_text = Text(
            "Edge lengths encode gravity!",
            font_size=36,
            color=GREEN
        ).move_to(DOWN * 5)
        self.play(Write(regge_text), run_time=0.8)

        # Flash the mesh
        self.play(
            mesh.animate.set_color(YELLOW),
            run_time=0.5
        )
        self.play(
            mesh.animate.set_color(BLUE_C),
            run_time=0.5
        )
        self.wait(1)

        # ===== CTA (150-180 seconds) =====
        self.play(
            FadeOut(mind_title), FadeOut(spacetime_text),
            FadeOut(mesh), FadeOut(regge_text),
            run_time=0.5
        )

        # Summary
        summary = VGroup(
            Text("The triangle is", font_size=48),
            Text("THE SHAPE", font_size=72, color=TRIANGLE_COLOR, weight=BOLD),
            Text("of reality", font_size=48),
        ).arrange(DOWN, buff=0.3).move_to(UP * 2)

        self.play(Write(summary), run_time=1.5)

        # Key insight
        insight = Text(
            "Zero degrees of freedom.\nMaximum structural integrity.",
            font_size=36,
            line_spacing=1.3
        ).move_to(DOWN * 1)
        self.play(Write(insight), run_time=1.2)

        # Final triangle
        final_triangle = RegularPolygon(n=3, color=TRIANGLE_COLOR, fill_opacity=0.8)
        final_triangle.scale(1.5).move_to(DOWN * 4)

        self.play(
            FadeIn(final_triangle, scale=0.5),
            Flash(final_triangle, color=TRIANGLE_COLOR, flash_radius=2.5),
            run_time=1
        )

        # CTA
        cta = VGroup(
            Text("Follow for more", font_size=40),
            Text("mind-blowing math", font_size=40, color=TRIANGLE_COLOR),
        ).arrange(DOWN, buff=0.2).move_to(DOWN * 6.5)

        self.play(Write(cta), run_time=1)
        self.wait(2)
