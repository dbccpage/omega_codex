import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.FarTests.FrameRules
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.SectionTerms

open GaussianFoundations.Laurent Grand Grand.Variety Filter in
theorem FormsAsCovers.Summit.Chart.Maps.andThen {K F E K' F' E' K'' F'' E'' : Type} [OpField K] [OpField F] [Consts K F] [HasPoints K F] [AddCommGroup E] [Module ℚ E]
    [OpField K'] [OpField F'] [Consts K' F'] [HasPoints K' F'] [AddCommGroup E'] [Module ℚ E'] [OpField K''] [OpField F''] [Consts K'' F''] [HasPoints K'' F'']
    [AddCommGroup E''] [Module ℚ E''] {a b d : ℕ} {A : Summit.Chart K F E a} {B : Summit.Chart K' F' E' b} {C : Summit.Chart K'' F'' E'' d} {i f g}
    {c : Summit.Change K' F' K'' F''} (h : A.Maps B i f) (k : B.Maps C c.hom g) : A.Maps C (c.hom ∘ i) (g.comp f) := by
  suffices le : (B.map c).variety.sections 0 ≤ C.variety.sections 0 from ⟨fun φ => (congrArg c.hom (h.x φ)).trans (k.x _),
    ((((B.change c).tendsto_sections 0).comp h.base).mono_right le).congr fun n => Set.image_image c.hom i (A.base n)⟩
  replace k : (B.map c).Maps C id g := ⟨k.x, k.base.congr fun _ => (Set.image_id _).symm⟩
  intro U u
  obtain ⟨t, p, ε, q, all⟩ := C.axioms.exists_of_moves u
  obtain ⟨s, z, le⟩ : ∃ s > 0, ∀ G : Val E'', B.H (G.comp g) ≤ s * C.H G :=
    let ⟨n, l⟩ := C.variety.exists_le (B.polytope.comp g); ⟨n + 1, by positivity, fun G => (l G).trans (mul_le_mul_of_nonneg_right (by simp) (C.variety.H_nonneg G))⟩
  filter_upwards [(B.map c).variety.eventually_finite 0, (B.map c).variety.eventually_move 0 (div_pos p z) q] with N fin ⟨σ, m, unit, y, small, dvd⟩
  replace le (G : Val E'') : t / s * B.H (G.comp g) ≤ t * C.H G := by grw [le G, ← mul_assoc, div_mul_cancel₀ _ z.ne']
  have mem {x} (m : x ∈ (B.map c).variety.𝒜 ((t / s) • B.H)) : x ∈ C.variety.𝒜 (t • C.H) :=
    C.variety.𝒜_mono (a := fun G => ((t / s) • B.H) (G.comp g)) (b := t • C.H) le (k.mem (D := (t / s) • B.H) m)
  refine all N fin ⟨σ, mem m, unit, y, small, fun x i => ?_⟩
  obtain ⟨β, m, e⟩ := dvd x i
  rw [zero_add] at m ⊢; exact ⟨β, mem m, e⟩

namespace FormsAsCovers.Summit.Fibres.Lifting
open Grand.Limit

variable {P Q R : Type} [Divisors P] [Divisors Q] [Divisors R] {a b c : ℕ} {X : Summit.Model P a} {Y : Summit.Model Q b} {Z : Summit.Model R c} {ρ : Q → P} {σ : R → Q}

theorem unit_snd : Prod.snd ∈ units (P × ℝ) := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)

theorem andThen (h : Lifting X Y ρ) (k : Lifting Y Z σ) : Lifting X Z (ρ ∘ σ) := by
  obtain ⟨⟨f⟩, ⟨g⟩⟩ := And.intro h.hom k.hom
  obtain ⟨⟨A, p, x⟩, B, q, y⟩ := And.intro f.weak g.weak
  exact ⟨⟨⟨⟨fun r => .inl ⟨ρ (σ r), fun _ => rfl⟩, fun c => k.pulls (h.pulls c)⟩, f.change.trans g.change, fun n => (g.exp n).comp (f.exp n),
    fun n => (f.maps n).andThen (g.maps n), fun n φ => (g.val n _).trans (congrArg (· ∘ σ) (f.val n φ)), A * B, mul_pos p q,
    fun r => (x _).trans ((mul_le_mul_of_nonneg_left (y r) p.le).trans_eq (mul_assoc ..).symm)⟩⟩, fun _ m => k.unit _ (h.unit _ m)⟩

variable (X) in
theorem toLine : Lifting X X.line Prod.fst := ⟨⟨X.toLine⟩, fun _ m => Submodule.mem_sup_left ⟨_, m, rfl⟩⟩

theorem line (h : Lifting X Y ρ) : Lifting X.line Y.line (Prod.map ρ id) := ⟨h.hom.map (·.line), fun _ m => by
  obtain ⟨_, ⟨u, o, rfl⟩, _, k, rfl⟩ := Submodule.mem_sup.1 m
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 k
  exact add_mem ((toLine Y).unit _ (h.unit u o)) (Submodule.smul_mem _ t unit_snd)⟩

theorem skip (h : Lifting X Y ρ) : Lifting X Y.line.line (ρ ·.1.1) := (h.andThen (toLine _)).andThen (toLine _)

end FormsAsCovers.Summit.Fibres.Lifting
