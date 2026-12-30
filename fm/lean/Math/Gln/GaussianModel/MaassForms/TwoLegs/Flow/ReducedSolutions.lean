import Gln.GaussianModel.MaassForms.TwoLegs.Flow.PolynomialDecomposition

noncomputable section
namespace Maass.Legs.Blocks.Flowing
open GaussianFoundations Finset NumberField Filter Jet Bubble Reduction Lin.Sub
open Ideles (Place pnorm)
open Motives.Fields (Fermat)
variable {K : Type} [Field K] [NumberField K] {L : Lin} [World L] {𝓜 : Blocks K L} {p m k j D : ℕ} {𝔭 : Place K} {Δ : ℝ} {X X' : Line 𝓜}

def surplus (X : Line 𝓜) (m D : ℕ) (V : L.Div) : ℝ :=
  (dist (plot 𝓜 (jetMat X.pts m D)) ((marks X m).comap .snd) - distAt V (plot 𝓜 (jetMat X.pts m D)) ((marks X m).comap .snd)) / 2

theorem sum_surplus (X : Line 𝓜) (m D) (S : Finset (Place K)) {Δ : Place K → ℝ} (h : ∀ 𝔭, 0 ≤ Δ 𝔭) :
    ∑ 𝔭 ∈ S, Δ 𝔭 * surplus X m D (Δ 𝔭 • 𝓜.div 𝔭) ≤ ht (plot 𝓜 (jetMat X.pts m D)) / 𝓜.scale := by
  have n := Neutral.comap (f := (.snd : Mat (Fin D ⊕ _) _)) (neutral_marks X m)
  have l := sum_distAt_liouville (s := S) (fun 𝔭 _ => Bubble.smul_div_nonneg 𝓜 (some 𝔭) (h 𝔭))
    (fun a _ b _ d => smul_div_inf 𝓜 (h a) (h b) (by simpa)) (finiteHeight_plot 𝓜 (a := jetMat X.pts m D)) n.1
  rw [n.2, mul_zero, add_zero, ← div_le_iff₀' two_pos, sum_div] at l
  rw [le_div_iff₀ 𝓜.scale_pos, sum_mul]
  exact l.trans_eq' (sum_congr rfl fun _ _ => by rw [map_smul, 𝓜.divisorDegree_div, smul_eq_mul, surplus]; ring)

theorem surplus_le (X : Line 𝓜) (m D) (𝔭 : Place K) (pos : 0 < Δ) :
    surplus X m D (Δ • 𝓜.div 𝔭) ≤ ht (plot 𝓜 (jetMat X.pts m D)) / (𝓜.scale * Δ) := by
  rw [← div_div, le_div_iff₀' pos]; simpa using sum_surplus X m D {𝔭} fun _ => pos.le

variable [Reductions L]

def reduced (X : Line 𝓜) (m D : ℕ) (V : L.Div) : (Red V).Sub (Fin D) := (red V (plot 𝓜 (jetMat X.pts m D)) ⊓ red V ((marks X m).comap .snd)).map .fst

theorem rk_reduced (X : Line 𝓜) (m D) {V} (P : PosDiv V) : rk (reduced X m D V) ≤ rk (X.sections m D) + surplus X m D V := by
  have e : rk (X.sections m D) = rk (plot 𝓜 (jetMat X.pts m D) ⊓ (marks X m).comap .snd) := sections_eq X m D ▸ rk_map_eq fun x h z => by
    have k := mem_plot.1 h.1
    rw [show (fun i => x (.inl i)) = 0 by simpa using z, _root_.map_zero] at k
    ext (i | i); exacts [by simpa using congrFun z i, congrFun k.symm i]
  exact (rk_map_le ..).trans (by rw [rk_inf_red P, e, surplus])

theorem mem_reduced {ι : Type} [Finite ι] {Y : L.Sub ι} (f : Mat ι (Fin D)) (int : ∀ c : X.pts, 𝔭.valuation K c ≤ 1) (pos : 0 < Δ)
    (h : ∀ c : X.pts, ∃ z, Reduces (red (Δ • 𝓜.div 𝔭)) z (fun _ => 0) ∧
      ∀ y ∈ Y, ∀ i : Fin m, (fun _ => (aff c.1 1 • poly 𝓜 (f.app y)).val i - z y i) ∈ X.mark c)
    {x x'} (hx : x ∈ red (Δ • 𝓜.div 𝔭) Y) (e : f.app x = x') : x' ∈ reduced X m D (Δ • 𝓜.div 𝔭) := by
  subst e
  obtain ⟨u, R⟩ := reduces 𝓜 (p := 𝔭) ⟨_, (exists_size X.pts).choose_spec.2 m D⟩
    (fun n k i => (map_mul ..).trans_le (mul_le_one' (valuation_natCast ..) ((map_pow ..).trans_le (pow_le_one' (int k.1.1) _)))) pos
  suffices u (f.app x) ∈ red _ (marks X m) from
    ⟨Sum.elim (f.app x) (u (f.app x)), ⟨(R.rel_iff (rel_plot 𝓜) _ _).2 rfl, (red_comap _ (neutral_marks ..)).ge (by simpa using this)⟩, by simp⟩
  rw [marks, Lax.map_pi]; refine Lin.Sub.mem_pi.2 fun c => ?_
  obtain ⟨z, Z, h⟩ := h c
  have := (((Reduces.mat (.pull (c, ·))).comp (R.comp (.mat f))).sub Z).mapsTo (Y := (X.mark c).pow _)
    (fun y hy => Lin.Sub.mem_pow.2 fun i => by simpa [op_jetMat] using h y hy i) x hx
  simpa using! this

theorem sections_le_reduced (int : ∀ c : X.pts, 𝔭.valuation K c ≤ 1) (pos : 0 < Δ) : red _ (X.sections m D) ≤ reduced X m D (Δ • 𝓜.div 𝔭) := fun x h => by
  refine mem_reduced 1 int pos (fun c => ⟨fun _ => 0, by simpa using! Reduces.mat (φ := red (Δ • 𝓜.div 𝔭)) (0 : Mat (Fin D) (Fin m)), fun y hy i => ?_⟩) h (by simp)
  simpa using (obeys_iff_jet (X.off _) one_ne_zero).1 (mem_sols.1 (mem_sections.1 hy) c) i i.2

theorem parts_le_reduced (H : ∀ c ∈ X'.pts, ∃ b, X.mark b = X'.mark c ∧ Fermat p 𝔭 b c) (pos : 0 < Δ) (le : Δ ≤ k * Real.log (pnorm 𝔭)) :
    red _ (parts X p (p * (m + k)) D) ≤ pi fun _ : Fin p => reduced X' m D (Δ • 𝓜.div 𝔭) := fun x h => Lin.Sub.mem_pi.2 fun r => by
  choose b mark fermat using fun c : X'.pts => H c c.2
  have Z c := Reduces.sum (s := univ) fun s _ => (reduces_down (𝓜 := 𝓜) (fermat c) pos le m D r s).comp (.mat (.pull (s, ·)))
  simp only [sum_const_zero] at Z
  refine mem_reduced (.pull (r, ·)) (fun c => (fermat c).right) pos (fun c => ⟨_, Z c, fun y hy i => ?_⟩) h (by simp)
  obtain ⟨y, s, rfl⟩ := Blocks.mem_image.1 hy
  have o := (obeys_iff_jet (X.off _) one_ne_zero).1 (mem_sols.1 (mem_sections.1 s) (b c))
  have v : poly 𝓜 y - high (b c) (p * (m + k)) • poly 𝓜 y ∈ valued (X'.mark c) := by
    rw [high, sub_smul, one_smul, sub_sub_cancel, mul_smul, mul_smul, ← mark]
    exact smul_valued ((mem_valued (X.off _)).2 fun i => by rw [low_val]; split; exacts [o i ‹_›, zero_mem _]) _
  have e s : poly 𝓜 ((Mat.pull (s, ·)).app (op 𝓜 (Jet.mat (fun i : Fin p × Fin D => down i.1) (·.2) (p * D)) y)) =
    (down s : Ops K) • poly 𝓜 y := by rw [Mat.pull_app, poly_down]
  convert v (aff c.1 1 * down r) i using 2
  rw [Finset.sum_apply]
  simp only [op_mat _ _ _ i, e, mul_smul, ← Pol.sum_val, ← smul_sum, sum_up_down r.pos, smul_sub, Pol.sub_val]

theorem rk_lower (H : ∀ b ∈ X.pts, ∃ c, X'.mark c = X.mark b ∧ Fermat p 𝔭 b c) (hp : 0 < p) (pos : 0 < Δ) (le : Δ ≤ k * Real.log (pnorm 𝔭)) (m D) :
    p * rk (X'.sections (m + k) D) ≤ rk (X.sections (p * m) (p * D)) + surplus X (p * m) (p * D) (Δ • 𝓜.div 𝔭) := by
  choose c mark fermat using fun b : X.pts => H b b.2
  let a := Jet.mat (K := K) (fun i : Fin p × Fin D => down i.1) (·.2) (p * D)
  let S := pi fun _ : Fin p => X'.sections (m + k) D
  refine le_trans (b := rk (red (Δ • 𝓜.div 𝔭) (preimage 𝓜 a S))) ?_ ((rk_mono fun x h => ?_).trans (rk_reduced X _ _ (𝓜.posDiv _ pos)))
  · have e : rk (preimage 𝓜 a S) = rk (plot 𝓜 a ⊓ S.comap .snd) := rk_map_eq fun x h z => by
      have k := mem_plot.1 h.1
      rw [show (fun i => x (.inl i)) = 0 by simpa using z, _root_.map_zero] at k
      ext (i | i); exacts [by simpa using congrFun z i, congrFun k.symm i]
    have s : rk (S.comap (.snd : Mat (Fin (p * D) ⊕ _) _)) = p * D + p * rk (X'.sections (m + k) D) := by
      rw [show S.comap (.snd : Mat (Fin (p * D) ⊕ _) _) = Lin.Sub.prod ⊤ S by ext; simp]; simp [S]
    have t := rk_le_card (plot 𝓜 a ⊔ S.comap .snd)
    have g := rk_graph (rel_plot 𝓜 (a := a))
    have := rk_sup_add_inf (plot 𝓜 a) (S.comap .snd)
    rw [(red _).rk_eq, e]; simp at t g; linarith
  have Z b := Reduces.sum (s := univ) fun r _ => reduces_up (𝓜 := 𝓜) (fermat b) pos le m (p * D) r
  simp only [sum_const_zero] at Z
  refine mem_reduced 1 (fun b => (fermat b).left) pos (fun b => ⟨_, Z b, fun y hy i => ?_⟩) h (by simp)
  have v (r : Fin p) : (down r : Ops K) • poly 𝓜 y - high (c b) (m + k) • (down r : Ops K) • poly 𝓜 y ∈ valued (X.mark b) := by
    have o := (obeys_iff_jet (X'.off _) one_ne_zero).1 (mem_sols.1 (mem_sections.1 (Lin.Sub.mem_pi.1 (Blocks.mem_preimage.1 hy) r)) (c b))
    rw [poly_down] at o
    rw [high, sub_smul, one_smul, sub_sub_cancel, mul_smul, mul_smul, ← mark]
    exact smul_valued ((mem_valued (X'.off _)).2 fun i => by rw [low_val]; split; exacts [o i ‹_›, zero_mem _]) _
  convert sum_mem (t := univ) fun r _ => v r (aff b.1 1 * up r) i using 2
  conv_lhs => rw [Mat.one_app, ← sum_up_down hp (poly 𝓜 y)]
  simp only [Finset.sum_apply, op_mat _ _ _ i, mul_smul, Pol.sum_val, smul_sum, smul_sub, Pol.sub_val, sum_sub_distrib]

theorem rk_upper (H : ∀ c ∈ X'.pts, ∃ b, X.mark b = X'.mark c ∧ Fermat p 𝔭 b c) (hp : 0 < p) (pos : 0 < Δ) (le : Δ ≤ k * Real.log (pnorm 𝔭)) (m D) :
    rk (X.sections (p * (m + k)) (p * D)) ≤ p * (rk (X'.sections m D) + ht (plot 𝓜 (jetMat X'.pts m D)) / (𝓜.scale * Δ)) := by
  grw [← surplus_le X' m D 𝔭 pos, ← rk_reduced X' m D (𝓜.posDiv _ pos)]
  simpa [rk_parts hp] using rk_mono (parts_le_reduced (m := m) (D := D) H pos le)

theorem frobenius {E} (H : ∀ c ∈ X'.pts, ∃ b, X.mark b = X'.mark c ∧ Fermat p 𝔭 b c) (h : 0 ∈ X.unmarkedPoints₂) (h' : 0 ∈ X'.unmarkedPoints₂) (hp : 0 < p)
    (pos : 0 < Δ) (le : Δ ≤ k * Real.log (pnorm 𝔭)) (d : E + j * #X'.pts < D) (m) :
    p * j * exc (red (Δ • 𝓜.div 𝔭) (X'.step m 0 E)) (red _ (X.step (p * (m + k)) 0 (p * (D + 2 * j * #X.pts)))) + rk (X.sections (p * (m + k)) (p * D)) ≤
      p * (rk (X'.sections m D) + 2 * (ht (plot 𝓜 (jetMat X'.pts m D)) / (𝓜.scale * Δ))) := by
  have P := 𝓜.posDiv (some 𝔭) pos
  have small := sections_le_reduced (X := X') (m := m) (D := D) (fun c => (H c c.2).choose_spec.2.right) pos
  have big := parts_le_reduced (m := m) (D := D) H pos le
  have r := (rk_reduced X' m D P).trans (add_le_add le_rfl (surplus_le X' m D 𝔭 pos))
  have l : j ≤ D := by nlinarith [card_pos.2 ⟨0, X'.unmarkedPoints_subset₂ h'⟩]
  have dd : ddeg (Δ • 𝓜.div 𝔭) = 𝓜.scale * Δ := by simp [𝓜.divisorDegree_div, mul_comm]
  generalize Δ • 𝓜.div 𝔭 = V at *
  generalize reduced X' m D V = S at *
  let f : Mat (Fin D) (Fin j) := .pull (Fin.castLE l)
  let g : Mat (Fin p × Fin D) (Fin p × Fin j) := .pull (Prod.map id (Fin.castLE l))
  obtain ⟨b, low⟩ := ht_sections X' m D
  have e₁ : exc ((red V (X'.step m 0 E)).pow (Fin j)) (S.map f) ≤ ht (plot 𝓜 (jetMat X'.pts m D)) / (𝓜.scale * Δ) := by
    grw [← Lax.map_pow, excess_mono₃ ((red V).mono (le_jets h' l d)) (Lin.Sub.map_mono f small), excess_of_ge₂ ((red V).map_le _ f),
      le_div_iff₀' (mul_pos 𝓜.scale_pos pos), ← dd, mul_sub,
      mul_rk_map_red P.nonneg, (red V).rk_eq, lenAt_liouville f V b, ← ht_nonneg (Bdl.map b), ← ht_nonneg (Bdl.inf b (Bdl.comap Bdl.bot))]
    simpa
  have e₂ : exc (pi fun _ : Fin p => S.map f) ((red V (X.step (p * (m + k)) 0 (p * (D + 2 * j * #X.pts)))).pow _) ≤
      p * rk S - rk (X.sections (p * (m + k)) (p * D)) := by
    refine (excess_mono₃ (fun x m => ?_) ?_).trans ((excess_map_le₃ g _ _).trans ((excess_of_ge₂ big).trans_le (by simp [rk_parts hp])))
    · choose y s e using fun r => Lin.Sub.mem_map.1 (Lin.Sub.mem_pi.1 m r)
      exact Lin.Sub.mem_map.2 ⟨fun i => y i.1 i.2, Lin.Sub.mem_pi.2 s, funext fun i => by simpa [f, g] using congrFun (e i.1) i.2⟩
    · rw [← Lax.map_pow]; exact ((red V).map_le _ g).trans ((red V).mono (parts_le h l))
  have t := (excess_triangle₄ (pi fun _ : Fin p => (red V (X'.step m 0 E)).pow (Fin j)) _ _).trans (add_le_add le_rfl e₂)
  rw [excess_pi₂, show (pi fun _ : Fin p => (red V (X'.step m 0 E)).pow (Fin j)) = (red V (X'.step m 0 E)).pow _ by ext; simp, GaussianFoundations.excess_pow] at t
  grw [e₁, r] at t; simp at t; linarith

end Maass.Legs.Blocks.Flowing
