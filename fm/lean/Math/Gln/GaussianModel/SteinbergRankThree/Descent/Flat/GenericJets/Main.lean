import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.GenericJets.TermSections
import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Jets.Main
import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Hulls.Main

namespace SteinbergRankThree.Descent.Base

open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Hodge Hodge.Variety Filter Topology Descent.Flat

variable {G : HaarGroup} {A : Base G} {F : A.Over} {D : F.SurfaceClass} (I : F.Imitates D) (t : Twist F I.𝓕) (h : F.Shares) {T : Frame A.Ω G A.P} {ψ : Profile G}

theorem Twist.unit_term {𝓕 : Family F.V} (t : Twist F 𝓕) (m : T ∈ A.v.frames) (n) : (F.ground.frame (t.frame n T)).unit * 𝓕.unit n ^ 2 = T.unit := by
  have := (F.ground.frame (t.frame n T)).rk_space; have p := T.width_pos
  rw [← F.ground.map_space (t.mem n m), F.ground.emb.rk_eq (A.v.const_space (t.mem n m)), t.rk_eq n m, T.rk_space, F.ground.width_eq (t.mem n m),
    t.width_eq n m, show (1 : Scaling G).scale = 1 from rfl] at this
  field_simp at this; linarith

include h

theorem Over.Imitates.exists_reduced (m : T ∈ A.v.frames) (f : A.S.Fits T ψ)
    (o : ∀ n, On T.sitesᶜ (I.N n) ∧ On T.sitesᶜ (I.R n) ∧ On T.sitesᶜ (I.B n)) : letI L n := F.ground.frame (t.frame n T); letI r n := exc (I.N n) (I.B n)
    ∃ K > 0, ∃ p : ℕ → {M : F.Ω.Sub Unit // F.v.const M} × F.Ω.Map Unit Unit, ∀ ε > 0, ∀ᶠ n in I.𝓕.𝒰, rk (p n).1.1 ≤ K * r n ∧
      Reduced F.consts F.v.const F.fns (I.N n ⊓ (L n).space) (F.v.jets (L n) (I.𝓕.unit n • ψ) (I.B n)) (r n / exc (I.R n) (I.B n)) (ε * r n)
        (p n).1 (p n).2 := by
  have c := I.pos T.width_pos; have := T.unit_pos; have := ψ.area_nonneg
  have : Nonempty {M : F.Ω.Sub Unit // F.v.const M} := ⟨⊤, by simp⟩
  refine ⟨2 * I.C T.width * T.unit, by positivity, ?_⟩
  apply exists_diagonal_pos (A := fun _ => {M : F.Ω.Sub Unit // F.v.const M} × F.Ω.Map Unit Unit) (p := fun ε n p =>
    rk p.1.1 ≤ _ * exc (I.N n) (I.B n) ∧ Reduced _ _ _ (I.N n ⊓ (F.ground.frame (t.frame n T)).space)
      (F.v.jets (F.ground.frame (t.frame n T)) (I.𝓕.unit n • ψ) (I.B n)) (exc (I.N n) (I.B n) / exc (I.R n) (I.B n)) (ε * exc (I.N n) (I.B n)) p.1 p.2)
  swap; exact fun _ l h => ⟨h.1, h.2.mono (mul_le_mul_of_nonneg_right l (by simp))⟩
  intro ε e
  have d : 0 < ε / ((2 * (ψ.area / I.C T.width) + 5) * ((2 * I.C T.width + 1) * T.unit)) := by positivity
  filter_upwards [I.sparse _ d, I.few T.width_pos _ d, I.rational.over] with n sp few x
  have u := I.𝓕.unit_pos n
  have w : (F.ground.frame (t.frame n T)).width = I.𝓕.unit n * T.width := by simp [F.ground.width_eq (t.mem n m), t.width_eq n m]
  obtain ⟨a, b, k, le⟩ := I.mem n
  rw [← t.sites_eq n m] at o
  obtain ⟨M, π, r, l⟩ := exists_reduced_jets (t.mem n m) (t.fits_term m f n) h a b k le (o n).1 (o n).2.1 (o n).2.2 (by simpa using x.pos) d c
    (by positivity) sp (few _ (F.ground.mem (t.mem n m)) w)
  rw [t.unit_term m n] at r l
  exact ⟨(⟨M, r.const⟩, π), l, r.mono (by rw [Divisor.area_smul, max_eq_left u.le]; field_simp; rfl)⟩

theorem Over.Imitates.exists_spread (d : F.IsTrue D) : ∃ (Z : ℕ → F.Ω.Sub Unit) (S : Set Site), S.Countable ∧ (∀ n, F.v.field (Z n) ∧ On S (Z n)) ∧
    t.terms.range (ulim I.𝓕.𝒰 Z) ∧ rk (ulim I.𝓕.𝒰 Z) < 1 ∧ (I.𝓕.Rational fun n => sys ⊤ (Z n)) ∧ (I.𝓕.proj fun n => sys ⊤ (Z n)) ⬝ D ≠ 0 ∧
    ∀ ε > 0, ∀ᶠ n in I.𝓕.𝒰, ∃ d : Spread F.consts S ∅ ε, F.v.const d.Q ∧ F.v.const d.map.graph ∧ d.Dense F.consts ⊤ ∧ d.Dense F.fns (Z n) := by
  obtain ⟨c, plus, minus⟩ := d.nef
  obtain ⟨w, w0, narrow⟩ := exists_pos_mul_lt (abs_pos.2 I.meets) c
  obtain ⟨S, s, o⟩ := Site.exists_large (p := fun S => ∀ n, On S (I.N n) ∧ On S (I.R n) ∧ On S (I.B n))
    (by simp only [eventually_countable_forall, eventually_and, eventually_on, and_self, implies_true])
  obtain ⟨T, m, rfl, off⟩ := A.v.exists_frame_off s w0
  replace o (n) := (o n).imp (On.compl · off) (And.imp (On.compl · off) (On.compl · off))
  have b (n) := functions_le_field F (I.mem n).2.2.1
  obtain ⟨ψ, ne, f, rat, meets, slow⟩ := t.exists_jets plus minus m (fun n => ⟨(I.mem n).1, b n⟩) (fun n => ⟨(o n).1, (o n).2.2⟩) I.rational
    (I.bounded w0) (I.pos w0) narrow
  obtain ⟨K, K0, p, red⟩ := I.exists_reduced t h m f o
  have sites (n) := (F.ground.sites_eq (t.mem n m)).trans (t.sites_eq n m)
  have dom (n) : F.v.dom (F.ground.frame (t.frame n T)) (I.B n) := ⟨b n, sites n ▸ (o n).2.2⟩
  obtain ⟨a, a0, target⟩ : ∃ a > 0, ∀ n, letI L := F.ground.frame (t.frame n T)
      exc (I.N n ⊓ L.space) (F.v.jets L (I.𝓕.unit n • ψ) (I.B n)) = a * exc (I.N n) (I.B n) := by
    refine ⟨T.unit * ψ.area, mul_pos T.unit_pos (Divisor.area_pos.2 ne), fun n => ?_⟩
    have := F.v.excess_inf_space_jets₂ (F.ground.mem (t.mem n m)) (t.fits_term m f n) (dom n) (I.mem n).1 (sites n ▸ (o n).1)
    simpa [Cut.pow_unit, (I.𝓕.unit_pos n).le, ← t.unit_term m n, mul_assoc] using this
  choose Z z normal using fun n => exists_normal F.v.rich F.v.tower.const_le (p n).1.2
    (F.v.field_jets (F.ground.mem (t.mem n m)) (t.fits_term m f n) (dom n))
  obtain ⟨S, s, oz⟩ := exists_on_family Z
  choose Q φ oq normal using fun n => normal n S s
  have big : ∀ᶠ n in I.𝓕.𝒰, 0 < exc (I.N n) (I.B n) ∧ Q n ≠ ⊥ ∧ exc (I.N n) (I.B n) ≤ 2 / a * rk (Q n) ∧ rk (Z n) ≤ 1 - a / 2 / K := by
    filter_upwards [red _ (half_pos a0), I.rational.over] with n ⟨le, r⟩ x
    have pos : 0 < exc (I.N n) (I.B n) := by simpa using x.pos
    have l := r.exc_le_add_of_reduced; have N := normal n
    rw [target, excess_eq_rank_sub_rank_inf₂ (p n).1.1, ← rk_inf_preimage N.rk_eq N.image, inf_comm, ← N.kernel, N.indep.rk_inf, ← N.rk_eq] at l
    rw [← N.rk_eq] at le
    refine ⟨pos, fun e => ?_, ?_, ?_⟩
    · rw [e, rk_bot] at l; linarith [mul_pos a0 pos]
    · field_simp; linarith [mul_nonneg (rk_nonneg (Z n)) (rk_nonneg (Q n))]
    · field_simp; nlinarith [show rk (Z n) ≤ 1 by simpa using rk_mono (le_top (a := Z n))]
  have gap : 0 < a / 2 / K := by positivity
  have ov : I.𝓕.Over fun n => sys ⊤ (Z n) := big.mono fun n h => Sys.over_sys.2 ⟨by simp, z n, by simp [exc]; linarith [h.2.2.2]⟩
  obtain ⟨up, down⟩ : letI L n := F.ground.frame (t.frame n T); letI X n := sys (I.N n ⊓ (L n).space) (F.v.jets (L n) (I.𝓕.unit n • ψ) (I.B n))
      I.𝓕.Covers (fun n => sys ⊤ (Z n)) X ∧ I.𝓕.Covers X fun n => sys ⊤ (Z n) := by
    simp only [Family.Covers, ← forall_and, ← eventually_and]
    intro ε e
    filter_upwards [red _ (mul_pos e a0), big] with n ⟨_, r⟩ ⟨pos, ne, _⟩
    obtain ⟨J, j, le, small⟩ := r.relations
    have := covers_of_relations r.const (F.v.const.inf (I.mem n).1 (F.v.const_space (F.ground.mem (t.mem n m)))) j r.le le
      ((mul_pos a0 pos).trans_eq (target n).symm) (ε := ε) (by rwa [target, ← mul_assoc])
    refine this.imp ?_ ?_ <;> exact fun h X x Λ l => (normal n).hull_eq F.v.rich ne l x ▸ h X x Λ l
  refine ⟨Z, S, s, fun n => ⟨z n, oz n⟩, slow Q Z φ (2 / a) ?_,
    (le_of_tendsto (tendsto_rk_ultralimit ..) (big.mono fun _ h => h.2.2.2)).trans_lt (by linarith), down.rational rat ov,
    by rwa [down.proj_eq up rat ov], fun ε e => ?_⟩
  · filter_upwards [red 1 one_pos, big] with n r l
    have N := normal n
    exact ⟨N.const, N.map, z n, N.indep, N.image ▸ r.2.le, N.kernel, l.2.2.1⟩
  · filter_upwards [red (ε * a / 2) (by positivity), big] with n r ⟨pos, ne, l, _⟩
    exact r.2.exists_spread (normal n) (consts_le_const F) (div_pos pos (pos.trans_le (excess_mono₃ (I.mem n).2.2.2 le_rfl))) ne (oq n)
      (by grw [l]; field_simp; rfl)

end SteinbergRankThree.Descent.Base
