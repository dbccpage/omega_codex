import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FirstSlices.SummandTotals
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Spans.Defs

set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Products.First

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Finset Filter Topology Order.Ideal Products.Lat Products.Lat.Stage
open Summit.Model (dim)
open Summit.Model.Over (IsRegular)
open Transport (IsAmple Dom)

variable {P ι : Type} [Divisors P] {d : ℕ} [NeZero d] (X : Summit.Model P d) (H : (convex P).Convex)

def polys : Submodule ℝ (Deg H → ℝ) where
  carrier := {χ | ∀ a ⦃h⦄, IsAmple (X.self.all.rich H) h → ∃ p : Polynomial ℝ, ∀ t : ℚ, χ ((t : ℝ) • h + a) = p.eval ↑t}
  zero_mem' _ _ _ := ⟨0, by simp⟩
  add_mem' x y a _ amp := let ⟨p, u⟩ := x a amp; let ⟨q, v⟩ := y a amp; ⟨p + q, fun t => by rw [Pi.add_apply, u, v, Polynomial.eval_add]⟩
  smul_mem' c _ x a _ amp := let ⟨p, u⟩ := x a amp; ⟨c • p, fun t => by rw [Pi.smul_apply, u, Polynomial.eval_smul]⟩

variable {X H} {Y : X.Over} {χ : Deg H → ℝ} {a c h : Deg H} {F : Frame ι X H} {E : Stage F} {g w : Point}

theorem shift_mem (m : χ ∈ polys X H) (s) : Rough.shift s χ ∈ polys X H := fun a _ amp => by simpa only [Rough.shift_apply, add_assoc] using m (a + s) amp

theorem chi_mem (E : Y.Cx H) : E.obj.chi ∈ polys X H := fun a _ amp => (exists_chi_poly E a amp).imp fun _ => And.right

theorem eq_zero_of_ball (m : χ ∈ polys X H) (amp : IsAmple (X.self.all.rich H) h) (z : ∀ g, Dom (X.self.all.rich H) h g → χ (g + c) = 0) : χ = 0 := by
  have line {a v} (amp : IsAmple (X.self.all.rich H) v) (k : ∀ᶠ n : ℕ in atTop, χ ((n : ℝ)⁻¹ • v + a) = 0) (t : ℚ) : χ ((t : ℝ) • v + a) = 0 := by
    obtain ⟨p, e⟩ := m a amp
    rw [e, p.eq_zero_of_infinite_isRoot (((Nat.frequently_atTop_iff_infinite.1 k.frequently).image (inv_injective.comp (Nat.cast_injective (R := ℝ))).injOn).mono
      (Set.image_subset_iff.2 fun n z => by simpa using (e (n : ℚ)⁻¹).symm.trans (by push_cast; exact z))), Polynomial.eval_zero]
  ext a
  obtain ⟨x, dom⟩ := (amp.eventually (a - c)).exists
  have far {v} (k : IsAmple (X.self.all.rich H) v) := line k (a := c) (((tendsto_natCast_atTop_atTop.eventually (amp.eventually v)).and (eventually_ne_atTop 0)).mono
    fun n d => z _ ((d.1.smul (by positivity)).congr (inv_smul_smul₀ (mod_cast d.2) h) rfl)) 1
  refine .trans (congrArg χ ?_) (line (amp.add dom.nef) (a := h + (x • h + (a - c)) + c) (.of_forall fun n => .trans (congrArg χ ?_)
    (far ((amp.add dom.1).add ((X.self.all.rich H).nef.smul_mem (inv_nonneg.2 n.cast_nonneg) (amp.add dom.nef).nef)))) (-1)) <;> module

theorem eq_zero_of_convex (m : χ ∈ polys X H) (z : ∀ a : Deg H, IsConvex a.1 → χ a = 0) : χ = 0 :=
  eq_zero_of_ball (c := (X.self.all.axes H).h) m .polar fun g d => z _ (add_comm _ g ▸ d.1)

theorem exists_quot_poly {M : Y.Mod H} [∀ a, Module.Finite Y.Cᵐᵒᵖ (M.obj a)] {Z : GradedSubmodules M} (reg : IsRegular (GradedSubmodules.quot Z)) :
    ∃ χ ∈ polys X H, ∀ a : Deg H, IsConvex a.1 → χ a = dim (GradedSubmodules.quot Z) a :=
  ⟨_, chi_mem (Y := Y) ⟨((Y.all.axes H).of _).obj (GradedSubmodules.quot Z), GradedComplexes.fin_of_good (g := 0) fun n => ⟨reg _ (by rw [zero_add]; exact nsmul_mem H.2 n),
    Rk_finite (V := M.obj _ ⧸ Z.1 _) ⊤ ⊥⟩⟩, fun a c => GradedComplexes.chi_of_good (reg a c)⟩

theorem dim_quot {M : Y.Mod H} [∀ a, Module.Finite Y.Cᵐᵒᵖ (M.obj a)] (Z : GradedSubmodules M) (a) : dim (GradedSubmodules.quot Z) a = dim M a - xs (Z.1 a) ⊥ :=
  (congrArg ENNReal.toReal (Rk.top_bot_quotient _)).trans (relLength_of_le₂ le_top)

theorem hilbert_exact (w x) {M : Y.Mod H} (s : Rough.IsSheaf M) {Z : GradedSubmodules M} (reg : IsRegular (GradedSubmodules.quot Z)) (m : χ ∈ polys X H)
    (eq : ∀ a : Deg H, IsConvex a.1 → χ a = xs (Z.1 a) ⊥) : Rough.hilbert (F.step w x) (F.centre w • F.step w x) Z = χ := by
  have win := Frame.window (F := F) w x
  have am : IsAmple (Y.all.rich H) _ := win.ample; have := s.lengths
  have p : IsConvex (F.centre w • F.step w x - F.step w x).1 := Rough.convex_of (Rough.convex_nsmul am.cv (Lat.half d + 2 * F.margin w)) (by rw [Frame.centre]; module)
  generalize F.centre w • F.step w x = c at p; generalize F.step w x = h at am p
  have flat {a : Deg H} (k : IsConvex a.1) : Rough.submoduleKoszulLength am.axes.cen h Z a ≤ 0 := by
    have l := (Rough.submoduleKoszulLength_map_two_of_three (z := am.axes.cen) am.axes.mem (GradedSubmodules.proj Z) ⊤ a).2.1
    rw [top_inf_eq, show Rough.pre (GradedSubmodules.proj Z) ⊥ = Z from GradedSubmodules.ext fun _ => Submodule.ker_mkQ _, s.submoduleKoszulLength_top_eq_zero _ am.cv k, zero_add,
      show GradedSubmodules.map (GradedSubmodules.proj Z) ⊤ = ⊤ from top_unique fun a v _ => ((Z.1 a).mkQ_surjective v).imp fun _ e => ⟨trivial, e⟩] at l
    refine l.trans ?_
    rw [← Rough.tail_zero (z := am.axes.cen) am.axes.mem, Rough.tail, show Rough.chains _ (⊤ : GradedSubmodules (GradedSubmodules.quot Z)) 0 _ = ⊤ from Rough.chains_zero.trans (Submodule.pi_top _),
      Submodule.map_top, top_inf_eq]
    exact (Rk.real_eq_zero (Whole.exact_of_noZero (z := am.axes.cen) am.axes.mem (Δ := {b : Deg H | IsConvex b.1}) (Transport.Same.left (𝔸 := Y.all.axes H) (𝔸' := am.axes))
      (fun _ p j => ⟨Rough.convex_add p (Rough.convex_nsmul am.cv j) rfl, Rough.convex_add p (Rough.convex_nsmul (a := (Y.all.axes H).h) H.2 j) rfl⟩) reg k).linearMap_ker_eq.le).le
  obtain ⟨_, _, -, near⟩ := (Rough.exists_near d (d + 2)).choose_spec.2 (Rough.constants d).b (Rough.constants d).N _ (Rough.constants d).one.2
  have le {a : Deg H} (k : IsConvex a.1) := (Rough.koszulDefect_map_le_of_kerLen_eq_zero am.axes (fun n => (Rough.lens_unit (s.toSheaf.twist _ p) (Rough.convex_add k (Rough.convex_nsmul am.nef n) rfl)).1)
    (Rough.twist Z _)).trans (Rough.submoduleKoszulLength_twist.trans_le (flat (Rough.convex_add k p rfl)))
  replace near := (near am.axes (Rough.span am (s.toSheaf.twist _ p) (Rough.twist Z _)) ((Rough.constants d).window (Rough.isSharp_sharp am)) (fun _ => Rough.irregularity_sheafComplex_eq_zero _)
    fun j _ => le (Rough.convex_nsmul am.nef j)).2.2
  obtain ⟨O, e⟩ := Rough.exists_hilbert_eq h c Z
  refine sub_eq_zero.1 (eq_zero_of_ball (c := (2⁻¹ : ℝ) • h + (c - h)) (h := (2⁻¹ : ℝ) • h) (sub_mem (e ▸ chi_mem O) m) (am.smul (by simp)) fun g dom => sub_eq_zero.2 ?_)
  have u : IsConvex (g + (2⁻¹ : ℝ) • h).1 := Rough.convex_of dom.plus
  have := (near _ u (Rough.convex_add dom.minus (Rough.convex_nsmul am.cv (d + 1)) (show (d + 2) • h - _ = _ by module)) fun j _ => le (Rough.convex_add u (Rough.convex_nsmul am.nef j) rfl)).chi
  rw [Rough.dim_map_eq_of_kerLen_eq_zero (Rough.lens_unit (s.toSheaf.twist _ p) u).1 (Rough.twist Z (c - h)), mul_zero, abs_nonpos_iff, sub_eq_zero] at this
  rw [Rough.hilbert_eq am s p, ← add_assoc, eq _ (Rough.convex_add u p rfl), Rough.shift_apply, add_assoc _ (c - h), sub_add_sub_cancel, sub_self, add_zero]; exact this

theorem tendsto_smooth {τ A} (b : F.Bounds w τ A) {Z : E.Sub} (s : Z.IsSmooth g) {χ : ι → Deg H → ℝ} (m : ∀ n, χ n ∈ polys X H)
    (eq : ∀ n (a : Deg H), IsConvex a.1 → χ n a = xs ((Z n).1 (a + F.deg g n)) ⊥) : Tendsto (fun n => τ n (χ n) / E.unit n) F.𝒰 (𝓝 (test τ w g Z)) := fun U i => by
  obtain ⟨k, l⟩ := (hyperfilter ℕ).nonempty_of_mem (b.tendsto g Z i)
  refine mem_of_superset (f := F.𝒰.1) l fun n l => Set.mem_of_eq_of_mem (s := U) (y := τ n (poly w g Z k n)) ?_ l
  dsimp only
  rw [poly, map_smul, smul_eq_mul, inv_mul_eq_div]; congr 2
  exact (hilbert_exact w (k, n) (isSheaf_of ((E.sheaf n).twist _ (F.convex_deg g n))) (Z := GradedSubmodules.twist (Z n) _)
    (fun a c => (((E.Y n).all.axes H).good_twist (M := GradedSubmodules.quot (Z n))).2 (s n (by rwa [add_sub_cancel_right]))) (m n) (eq n)).symm

end FormsAsCovers.Summit.Products.First
