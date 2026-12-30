import Gln.GaussianModel.MaassForms.TwoLegs.ExactSolutions.FrameAction

noncomputable section
namespace Maass.Legs
open GaussianFoundations Polynomial Finset Filter Topology Exact
open Blocks.Jet (Short Tame TamePoly)
open scoped Classical
variable {τ : Scale} {F : Type} [Field F] [NumberField F] {L : Lin} [World L] {𝓜 : Matrices τ F Adic.Admissible L}
  {s t w D : ℝ} {n : τ → ℕ} {a c : F} {R : Set Site} {g : Equiv.Perm Site}

namespace Polys
variable (T : Polys 𝓜)

@[reducible] def ofChart {ι : τ → Type} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] (R : Chart ι) (e : ∀ i, ι i ≃ Fin (n i)) (h : IsLen n w) (p : 0 < w)
    (z : Exact.op 𝓜 R (fun _ => 1) = 1) : Polys 𝓜 where
  ι := ι
  chart := R
  poly i u := X ^ (e i u).1
  width := w
  width_pos := p
  tendsto := by simpa [Fintype.card_congr (e _)] using h.2
  degree_lt := by simp [Fintype.card_congr (e _)]
  admissible := .of_zero_one (by simp [em'])
  inverse := ⟨fun i => .of fun u k => if e i u = k then 1 else 0, .of_zero_one (by simp [em']), .of_forall fun i k l => by
    rw [Fintype.card_congr (e i), Fintype.card_fin] at l
    lift k to Fin (n i) using l; simp [Fin.val_inj, ← Equiv.eq_symm_apply]⟩
  ne_zero h := by
    have : (1 : L.Map Unit Unit) = 0 := by rw [← z, Exact.op]; convert h
    simpa using congrArg (rk ·.range) this

theorem whole_ofChart {ι : τ → Type} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] (R : Chart ι) (e) (h : IsLen n w) (p z) : (ofChart (𝓜 := 𝓜) R e h p z).whole = ⊤ := by
  have : (Exact.op 𝓜 R fun _ => 1).range = ⊤ := by simp [z]
  unfold whole; convert this

theorem coord_monomial (e : ∀ i, T.ι i ≃ Fin (n i)) (h : ∀ i u, T.poly i u = X ^ (e i u).1) : ∀ᶠ i in τ.𝒰, ∀ u p, T.coord i u p = p.coeff (e i u) := by
  filter_upwards [T.inverse.choose_spec.2] with i k u p
  have z j (m : j ∈ range (T.len i)) : T.inverse.choose i u j = if e i u = j then 1 else 0 := by
    simpa [h, Fin.val_inj] using congr(coeff $(k j (mem_range.1 m)) (e i u))
  rw [coord, sum_congr rfl fun j m => by rw [z j m]]; simp [len, Fintype.card_congr (e i)]

variable (𝓜) in
theorem exists_frame (p : 0 < w) (c : R.Countable) : ∃ T : Polys 𝓜, T.width = w ∧ T.whole = ⊤ ∧ Disjoint R T.sites := by
  have h := add_zero w ▸ (IsLen.floor (τ := τ) p.le).add (.const 1)
  obtain ⟨B, d, z⟩ := exists_chart 𝓜 (ι := fun i => Fin (⌊w * τ.N i⌋₊ + 1)) (by simpa using poly_of_tendsto h.2) (.of_forall fun _ => ⟨0⟩) c
  exact ⟨ofChart B (fun _ => .refl _) h p z, rfl, whole_ofChart .., d⟩

def move (g : Equiv.Perm Site) : Polys 𝓜 := { T with
  chart := T.chart.move g
  ne_zero h := T.ne_zero <| (perm g).onMap_injective <| Lin.Map.graph_injective <| by simpa [h] using 𝓜.perm_act T.chart g .one }

@[simp] theorem sites_move : (T.move g).sites = g '' T.sites := coe_image

theorem perm_K (d) : perm g (T.K d) = (T.move g).K d := by
  simp only [K, Emb.map_iSup]; refine iSup_congr fun m => iSup_congr fun h => iSup_congr fun _ => ?_
  rw [Hom.map_image, Lax.map_top]; congr 1; exact Lin.Map.graph_injective (by simpa using! 𝓜.perm_act T.chart g h)

theorem perm_sols {X : Marked F L} (h : ∀ b, perm g (X b) = X b) : perm g (T.sols X s) = (T.move g).sols X s := by simp [sols, perm_K, h, -K_zero]

def affine (a : F) (h : c ≠ 0) : Polys 𝓜 := { T with
  poly i u := (T.poly i u).comp (C a + C c * X)
  degree_lt i u := by simpa [natDegree_comp, h] using T.degree_lt i u
  admissible := let ⟨_, m, t⟩ := T.exists_tame; admissible_of_tame m fun _ e g _ v => ((t e g v).1.subst _).coeff
  inverse := by
    obtain ⟨⟨_, m, t⟩, k, l⟩ := And.intro T.exists_tame (exists_le_mul T.tendsto)
    refine ⟨fun i u n => T.coord i u ((C c⁻¹ * (X - C a)) ^ min n (k * τ.N i)), admissible_of_tame m fun _ e g u _ =>
      (t e g u).2 (.pow _ ⟨k, fun _ => min_le_of_right_le (by gcongr; simp [Blocks.size_eq])⟩), ?_⟩
    filter_upwards [l, T.expand] with i l e n lt
    simp only [← smul_comp, ← Polynomial.sum_comp, min_eq_left (lt.le.trans l)]
    rw [e _ (by simpa [natDegree_C_mul, h])]; simp [← mul_assoc, ← C_mul, h] }

theorem K_affine (h : c ≠ 0) {d d' : F →₀ ℝ} (e : ∀ b, d' b = d (a + c * b)) : (T.affine a h).K d' = T.K d := by
  have key (a c b : F) (k) (p : F[X]) : (X - C (a + c * b)) ^ k ∣ p → (X - C b) ^ k ∣ p.comp (C a + C c * X) := by
    rintro ⟨p, rfl⟩; rw [mul_comp, pow_comp]; exact (pow_dvd_pow_of_dvd ⟨C c, by simp; ring⟩ _).mul_right _
  refine iSup_congr fun m => iSup_congr fun _ => iSup_congr_Prop (forall₂_congr fun i v => ?_) fun _ => rfl
  refine ((Equiv.mulLeft₀ c h).trans (.addLeft a)).forall_congr fun b => ?_
  change _ ∣ ∑ u : T.ι i, m i u v • (T.poly i u).comp _ ↔ (X - C (a + c * b)) ^ ⌊d (a + c * b) * _⌋₊ ∣ _
  simp only [← smul_comp, ← Polynomial.sum_comp, e]
  refine ⟨fun k => ?_, key _ _ _ _ _⟩
  have back := key (-a / c) c⁻¹ (a + c * b)
  rw [show -a / c + c⁻¹ * (a + c * b) = b by field] at back
  replace back := back _ _ k
  have inv : (C a + C c * X).comp (C (-a / c) + C c⁻¹ * X) = X := Polynomial.funext fun x => by simp; field
  simpa only [comp_assoc, inv, comp_X] using! back

end Polys

variable {X X' : Marked F L}

theorem Marked.exists_on (X : Marked F L) (h : ∀ b, On R (X b)) : ∃ S ⊆ R, S.Countable ∧ ∀ b, On S (X b) :=
  have : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  On.exists_countable_family h

variable (𝓜) in
theorem Marked.exists_frame (X : Marked F L) (p : 0 < w) (c : R.Countable) : ∃ T : Polys 𝓜, T.width = w ∧ (∀ b, On T.sitesᶜ (X b)) ∧ Disjoint R T.sites := by
  obtain ⟨S, -, c', o⟩ := X.exists_on fun _ => on_univ _
  obtain ⟨T, e, -, d⟩ := Polys.exists_frame 𝓜 p (c.union c')
  rw [Set.disjoint_union_left] at d
  exact ⟨T, e, fun b => On.compl (o b) d.2.symm, d.1⟩

namespace Exact

theorem step_mono : Monotone (step 𝓜 X s a) := fun _ _ l => sSup_le_sSup fun _ ⟨T, η, m, w, h⟩ => ⟨T, η, m, w.trans l, h⟩

theorem step_anti (X : Marked F L) (a D) (l : s ≤ t) : step 𝓜 X t a D ≤ step 𝓜 X s a D := sSup_le_sSup fun _ ⟨T, η, m, w, o, y, h⟩ =>
  ⟨T, η, m, w, o, y, h.trans (sup_le_sup_right (inf_le_inf_left _ (inf_mono_fun fun _ _ => sup_le_sup_right (T.K_anti (Finsupp.single_mono l)) _)) _)⟩

theorem reads_move {T : Polys 𝓜} {Y d} (f : ∀ b, perm g (X b) = X b) : (∀ b, On T.sitesᶜ (X b)) ∧ On T.sitesᶜ Y ∧ Y ⊓ T.K 0 ≤ T.sols X s ⊔ T.K d →
    (∀ b, On (T.move g).sitesᶜ (X b)) ∧ On (T.move g).sitesᶜ (perm g Y) ∧ perm g Y ⊓ (T.move g).K 0 ≤ (T.move g).sols X s ⊔ (T.move g).K d := by
  simp only [← T.perm_sols f, ← T.perm_K, ← Hom.map_inf, ← Hom.map_sup, Emb.le_iff, T.sites_move, ← g.image_compl, on_image_perm]
  exact .imp_left fun h b => f b ▸ On.image (h b) g

theorem on_step (h : ∀ b, On R (X b)) : On R (step 𝓜 X s a D) := by
  obtain ⟨S, l, c, o⟩ := X.exists_on h
  refine ⟨S, l, c, fun g f => eq_of_le_of_rk_le ?_ (by simp)⟩
  conv_lhs => simp only [step, sSup_eq_iSup, Emb.map_iSup]
  exact iSup₂_le fun Y ⟨T, η, m, w, h⟩ => le_sSup ⟨T.move g, η, m, w, reads_move (fun b => On.fixed (o b) f) h⟩

theorem step_affine_le (h : c ≠ 0) (e : ∀ b, X' b = X (a + c * b)) (b) : step 𝓜 X s (a + c * b) D ≤ step 𝓜 X' s b D := by
  refine sSup_le_sSup fun Y ⟨T, η, m, w, o, y, l⟩ => ⟨T.affine a h, η, m, w, fun b => e b ▸ o _, y, ?_⟩
  have k b t : (T.affine a h).K (.single b t) = T.K (.single (a + c * b) t) := T.K_affine h (by simp [Finsupp.single_apply, h])
  simp only [Polys.sols, k, e, T.K_affine (d := 0) (d' := 0) h fun _ => rfl]
  exact l.trans (sup_le_sup_right (inf_le_inf_left _ (Finset.le_inf fun b m => Finset.inf_le (by simpa [e] using m))) _)

theorem step_affine (h : c ≠ 0) (e : ∀ b, X' b = X (a + c * b)) : step 𝓜 X' s 0 = step 𝓜 X s a := _root_.funext fun D =>
  le_antisymm (by simpa using step_affine_le (X := X') (X' := X) (a := -(c⁻¹ * a)) (inv_ne_zero h) (fun b => by rw [e]; congr 1; field) a)
    (by simpa using step_affine_le h e 0)

end Maass.Legs.Exact
