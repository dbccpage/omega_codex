import Gln.GaussianModel.Varieties.CycleClasses.Defs

set_option backward.isDefEq.respectTransparency false

namespace GaussianVarieties.Class
open Filter GaussianCohomology RamanujanBound RamanujanBound.Variety

variable {X Y Z W : Variety Qbar} {S T U V : Blocks} [e : Embedded X S] [e' : Embedded Y T] [Embedded Z U] [Embedded W V] {g h : X.G} {u v : S.ι → ℕ}

theorem unit_add (u v : S.ι → ℕ) : e.unit (u + v) = e.unit u + e.unit v := by simp only [Embedded.unit, ← map_add]; rfl

theorem unit_nsmul (n : ℕ) (u : S.ι → ℕ) : e.unit (n • u) = n • e.unit u := by simp only [Embedded.unit, ← map_nsmul]; rfl

theorem unit_zero : e.unit 0 = 0 := map_zero e.degree

variable (X) in
theorem generated_unit (u : S.ι → ℕ) : X.Generated (e.unit u) := e.generated fun _ => Int.natCast_nonneg _

theorem generated_cast (a : X.Generated g) (p : g = h := by first | rfl | module) : X.Generated h := p ▸ a

theorem generated_sub (l : u ≤ v) : X.Generated (e.unit v - e.unit u) := by
  obtain ⟨w, rfl⟩ := exists_add_of_le l
  simpa [unit_add] using generated_unit X w

theorem generated_system {σ : Type} (x : X.System σ) : X.Generated x.deg := .of_forms x.mem x.irr_le

theorem generated_cases (h : X.Generated g) : (∃ v, e.unit v = g) ∨ X.irr ≤ (⊥ : Ideal X.A).radical := by
  obtain ⟨g, rfl⟩ := e.degree.surjective g
  by_cases p : ∀ i, 0 ≤ g i
  · exact .inl ⟨fun i => (g i).toNat, by simp [Embedded.unit, p]⟩
  refine .inr ((generated_iff.1 h).trans (Ideal.radical_mono (Ideal.span_le.2 ?_)))
  rw [e.deg_eq]
  rintro _ ⟨f, m, rfl⟩
  suffices f = 0 by simp [this]
  refine MvPolynomial.eq_zero_iff.2 fun d => by_contra fun n => p fun i => ?_
  rw [← m n, Finsupp.weight_apply, Finsupp.sum, Finset.sum_apply]
  exact Finset.sum_nonneg fun s _ => nsmul_nonneg (by rw [Pi.single_apply]; positivity) _

theorem exists_system (h : X.Generated g) : ∃ x : X.System (Fin (S.width + 1)), x.deg = g := by
  obtain ⟨v, p⟩ | l := generated_cases h
  · exact ⟨e.axes v, p⟩
  · exact ⟨⟨g, 0, fun _ => zero_mem _, l.trans (Ideal.radical_mono bot_le)⟩, rfl⟩

instance : (Map.id X).Moderate := ⟨1, fun n _ => by simpa using Variety.Generated.zero⟩

instance : (X.fst Y).Moderate := ⟨1, fun n _ => generated_cast (X := X.prod Y) (Generated.zero.prod (generated_unit Y (T.units n)))
  (by rw [one_smul]; exact Prod.ext (sub_self _).symm (sub_zero _).symm)⟩

instance : (X.snd Y).Moderate := ⟨1, fun n _ => generated_cast (X := X.prod Y) ((generated_unit X (S.units n)).prod .zero)
  (by rw [one_smul]; exact Prod.ext (sub_zero _).symm (sub_self _).symm)⟩

instance (f : Map Y X) (g : Map Z Y) [a : f.Moderate] [b : g.Moderate] : (f.comp g).Moderate :=
  have ⟨C, a⟩ := a.out
  have ⟨D, b⟩ := b.out
  ⟨C * D, fun n h => generated_cast (((b n h).nsmul C).add ((a n h).comap g)) (by simp only [map_sub, map_nsmul, Map.comp_deg, AddMonoidHom.comp_apply]; module)⟩

instance moderate_pair (f : Map Z X) (g : Map Z Y) [f.Linear] [g.Linear] [a : f.Moderate] [b : g.Moderate] : (f.pair g).Moderate :=
  have ⟨C, a⟩ := a.out
  have ⟨D, b⟩ := b.out
  ⟨C + D, fun n h => generated_cast ((a n h).add (b n h)) (show _ = _ - (f.deg (e.unit (S.units n)) + g.deg (e'.unit (T.units n))) by module)⟩

instance (f : Map Z X) (g : Map W Y) [f.Linear] [g.Linear] [f.Moderate] [g.Moderate] : (f.prodMap g).Moderate :=
  moderate_pair (f.comp (Z.fst W)) (g.comp (Z.snd W))

theorem moderate_of (f : Map Y X) (h : ∀ n > 0, ∃ m : ℕ, S.units n ≤ m • 1 ∧ m • 1 ≤ T.units n) : f.Moderate := by
  obtain ⟨C, g⟩ := ((e'.polarises (u := 1) fun _ => one_pos).ample.eventually_generated (-f.deg (e.unit 1))).exists
  refine ⟨C, fun n p => ?_⟩
  obtain ⟨m, a, b⟩ := h n p
  exact generated_cast (((g.nsmul m).add ((generated_sub a).comap f)).add ((generated_sub b).nsmul C)) (by simp only [unit_nsmul, map_sub, map_nsmul]; module)

theorem _root_.RamanujanBound.Variety.Map.moderate_of_moving (f : Map Y X) (h : ∀ i, T.moving i) : f.Moderate :=
  moderate_of f fun n p => ⟨n, fun i => by by_cases m : S.moving i <;> simp [Blocks.units, m]; exact p, fun i => by simp [Blocks.units, h]⟩

theorem _root_.RamanujanBound.Variety.Map.moderate_of_fixed (f : Map Y X) (h : ∀ i, S.moving i = false) : f.Moderate :=
  moderate_of f fun _ p => ⟨1, fun i => by simp [Blocks.units, h], T.units_pos p⟩

end GaussianVarieties.Class
