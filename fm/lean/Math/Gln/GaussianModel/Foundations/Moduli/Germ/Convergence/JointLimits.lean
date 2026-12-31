import Gln.GaussianModel.Foundations.Moduli.Germ.Convergence.Shift
import Gln.GaussianModel.Foundations.Moduli.Germ.Convergence.Placement
import Gln.GaussianModel.Foundations.Moduli.Germ.Convergence.DiagonalArgument
import Gln.GaussianModel.Foundations.Moduli.Regular.Limit

noncomputable section
namespace GaussianFoundations.Moduli.Germ.Stages
open Lin.Sub Set Rules GaussianFoundations.Flow Filter Topology
open Real (exp exp_pos)
variable {L : Lin} [World L] [Sheaves L] [Places L] {c : SmoothCurve L} {ℓ ε : ℝ}

structure Start where
  ξ : ℝ
  χ : ℝ → ℝ
  (w δ : ℝ)
  n : ℕ

abbrev Start.stage (a : Start) (h : ℝ) (k : ℕ) : Stage := ⟨a.χ, a.w, a.δ, a.n, h, k⟩
def Start.cuts (a : Start) : Cuts := Stages.cuts (a.stage 1 1) a.ξ
def Start.profile (a : Start) : line → ℝ := Stages.profile (a.stage 1 1) a.ξ

variable (c ℓ) in
structure Start.Good (a : Start) (j ε : ℝ) : Prop where
  valid {h k} : 0 < h → 0 < k → c.ValidStage (a.stage h k)
  support : a.χ.support ⊆ Icc (-(ℓ / 3)) (ℓ / 3)
  beyond : a.cuts.Beyond j ε

theorem Start.Good.admissible {a : Start} {j} (g : a.Good c ℓ j ε) : Admissible c ℓ a.ξ a.ξ 1 a.profile :=
  have v := g.valid one_pos one_pos
  have t := v.tame.smul (inv_pos.2 (exp_pos a.ξ)).le
  ⟨t.fin, continuous_onLine.2 t.continuous, fun n => by simpa using abs_le.2 (g.support (right_ne_zero_of_mul n)),
    by simpa [Start.profile, Stages.profile] using v.one⟩

variable {I : Type} {𝒰 : Ultrafilter I} {Ω : I → Lin} [∀ n, Tensor (Ω n)]

theorem exists_half (a : Start) (x : ∀ n, c.Valued (Ω n)) {h : I → ℝ} {k : I → ℕ} {S : I → Set Site} (P : ∀ n, Placed c (k n) (S n))
    (v : ∀ n, c.ValidStage (a.stage (h n) (k n))) {R R' : ℝ} (l : a.cuts.w + a.n * a.cuts.δ ≤ R') (l' : R' ≤ R)
    (wide : ∀ᶠ n in 𝒰, R * mass (θ a.ξ (h n)) ≤ k n) {K K₂ : ∀ n, (Ω n).Sub Unit} (o : ∀ n, On (S n)ᶜ (K₂ n))
    {α : Type} [Lattice α] [BoundedOrder α] [RankLattice α] (Λ : Limit 𝒰 K α) {X Y U : ℝ → ∀ n, (Ω n).Sub Unit}
    (hX : ∀ t n, X t n = x n ((P n).F.K (max t 0 • θ a.ξ (h n)))) (hY : ∀ t n, Y t n = x n ((P n).G.K (max t 0 • θ a.ξ (h n))))
    (hU : ∀ t n, U t n = x n ((P n).F.Γ ((P n).G.K (max t 0 • a.profile)))) (floor : ∀ n, K n = X R n ⊔ Y R' n ⊔ K₂ n) :
    ∃ s, Half K (X R ⊔ Y R') K₂ ⟨a.cuts, (R * R')⁻¹, X, Y, U, s⟩ ∧ IsSum (fun t => Λ.lim (X t)) (fun t => Λ.lim (Y t)) (fun t => Λ.lim (s t)) ∧
      ∀ᶠ n in 𝒰, Slabs.map ⟨a.cuts, (R * R')⁻¹, X, Y, U, s⟩ (· n) (latticeCorank ((X R ⊔ Y R') n)) =
        (slabs c (a.stage (h n) (k n)) a.ξ).map (fun Z => x n ((P n).J Z)) (k n ^ 2 : ℝ)⁻¹ := by
  let V n := slabs c (a.stage (h n) (k n)) a.ξ
  let s t n := x n ((P n).J ((V n).s t))
  have all n := all_slabs c (a.stage (h n) (k n)) a.ξ
  have eX t n : X t n = x n ((P n).J ((V n).x t)) := (hX t n).trans (congrArg (x n ·) ((P n).left _).symm)
  have eY t n : Y t n = x n ((P n).J ((V n).y t)) := (hY t n).trans (congrArg (x n ·) ((P n).right _).symm)
  have tame n := (v n).tame.smul (inv_pos.2 (exp_pos a.ξ)).le
  have eU t n : U t n = x n ((P n).J ((V n).u t)) :=
    (hU t n).trans (congrArg (x n ·) ((P n).diagonal (((tame n).smul (le_max_right t 0)).bdl _)).symm)
  have lies n {Z} (m : c.OnLegs Z) : On (S n) (x n ((P n).J Z)) := (x n).on ((P n).mem m).1 ((P n).mem m).2
  have mono n {Z Z'} (m : c.OnLegs Z) (m' : c.OnLegs Z') (l : Z ≤ Z') : x n ((P n).J Z) ≤ x n ((P n).J Z') :=
    (x n).mono ((P n).mem m).1 ((P n).mem m').1 (by rw [← inf_eq_left, ← (P n).inf, inf_eq_left.2 l])
  have anti (F : Rules.Factor c.square) {φ} (p : IsProfile φ) : Antitone fun t : ℝ => F.K (max t 0 • φ) := fun _ _ l =>
    F.K_anti (p.smul (le_max_right ..)) (p.smul (le_max_right ..)) (smul_le_smul_of_nonneg_right (max_le_max_right 0 l) p.1)
  have alg (F : Rules.Factor c.square) φ : c.Alg (F.K φ) := F.alg_K φ
  have aX : Antitone X := fun _ _ l n => by rw [hX, hX]; exact (x n).mono (alg _ _) (alg _ _) (anti _ (isProfile ..) l)
  have aY : Antitone Y := fun _ _ l n => by rw [hY, hY]; exact (x n).mono (alg _ _) (alg _ _) (anti _ (isProfile ..) l)
  have aU : Antitone U := fun _ _ l n => by
    rw [hU, hU]
    exact (x n).mono (c.alg_of_const ((P n).F.const_Γ _)) (c.alg_of_const ((P n).F.const_Γ _)) ((P n).F.Γ_mono (anti _ (tame n).profile l))
  have aS : Antitone s := fun _ _ l n => mono n (all n _).2.2.2 (all n _).2.2.2 ((isSum_slabs ..).anti l)
  have ind n φ ψ : Indep ((P n).F.K φ) ((P n).G.K ψ) := On.indep ((P n).F.on_K _) ((P n).G.on_K _) (P n).disjoint
  have inf {t u} (p : 0 ≤ t) (q : 0 ≤ u) n : X t n ⊓ Y u n ≤ s (t + u) n := by
    rw [hX, hY, ← (x n).map_inf_of_indep (alg _ _) (alg _ _) (ind ..), ← (P n).left, ← (P n).right, ← (P n).inf]
    exact mono n (Class.inf _ (all n _).1 (all n _).2.1) (all n _).2.2.2 ((isSum_slabs c (a.stage (h n) (k n)) _).inf_le p q)
  have sup {t u} (p : 0 ≤ t) (q : 0 ≤ u) n : s (t + u) n ≤ X t n ⊔ Y u n := by
    rw [hX, hY, ← (SmoothCurve.map_sup_iff _ (alg _ _) (alg _ _)).2 ((x n).map_inf_of_indep (alg _ _) (alg _ _) (ind ..)), ← (P n).left, ← (P n).right]
    exact (mono n (all n _).2.2.2 (Class.sup _ (all n _).1 (all n _).2.1) ((isSum_slabs c (a.stage (h n) (k n)) _).le_sup p q)).trans_eq
      (congrArg (x n ·) ((P n).sup (all n _).1 (all n _).2.1))
  obtain ⟨n, -⟩ := wide.exists
  have w : 0 ≤ a.cuts.w := mul_nonneg (exp_pos a.ξ).le (v n).w
  have δ : 0 < a.cuts.δ := mul_pos (exp_pos _) (v n).δ
  have p' : 0 < R' := (add_pos_of_nonneg_of_pos w (mul_pos (Nat.cast_pos.2 (v n).n) δ)).trans_le l
  have p := p'.trans_le l'
  have low : X R ⊔ Y R' ≤ s R' := sup_le ((aX l').trans fun n => by simpa [hY] using inf p'.le le_rfl n) fun n => by simpa [hX] using inf le_rfl p'.le n
  have H : Half K (X R ⊔ Y R') K₂ ⟨a.cuts, (R * R')⁻¹, X, Y, U, s⟩ := by
    have iX t n : Indep (X t n) (K₂ n) := ⟨_, eX t n ▸ lies n (all n t).1, o n⟩
    have iY t n : Indep (Y t n) (K₂ n) := ⟨_, eY t n ▸ lies n (all n t).2.1, o n⟩
    refine ⟨floor, fun n => (iX ..).sup_left (iY ..), ⟨by simp only [Slabs.unit]; positivity, aX, aY, aU⟩,
      fun t => ⟨iX t, iY t, fun n => ⟨_, (eU t n ▸ lies n (all n t).2.2.1 : On _ (U t n)), o n⟩, fun n => ⟨_, lies n (all n t).2.2.2, o n⟩⟩, fun {i} m => ?_⟩
    have : (i + 1 : ℝ) ≤ a.n := mod_cast m
    constructor <;> exact low.trans (aS (by dsimp only; nlinarith))
  refine ⟨s, H, ⟨fun _ _ l => Λ.mono (aS l), fun {t u} p q => ?_, fun p q => (Λ.mono (sup p q)).trans (Λ.lim_sup ..).le⟩, wide.mono fun n wide => ?_⟩
  · have z {Z} (l : Z ≤ X R ⊔ Y R') : Λ.lim Z = ⊥ := Λ.eq_bot fun n => floor n ▸ le_sup_of_le_left (l n)
    obtain k | k := le_total R t
    · simp [z (le_sup_of_le_left (aX k))]
    obtain k' | k' := le_total R' u
    · simp [z (le_sup_of_le_right (aY k'))]
    have e Z : Λ.lim (Z ⊔ (X R ⊔ Y R')) = Λ.lim Z := (Λ.lim_sup ..).trans (by rw [z le_rfl, sup_bot_eq])
    rw [← e (X t), ← e (Y u), ← e (s _), ← H.lim_inf Λ (X := X t ⊔ _) (Y := Y u ⊔ _)
      (fun n => ⟨le_sup_right, ((H.all t).1 n).sup_left (H.indep n)⟩) fun n => ⟨le_sup_right, ((H.all u).2.1 n).sup_left (H.indep n)⟩]
    exact Λ.mono fun n => (cross_le (aX k n) (aY k' n)).trans (sup_le_sup_right (inf p q n) _)
  · refine (Slabs.mk.injEq ..).mpr ⟨rfl, ?_, funext (eX · n), funext (eY · n), funext (eU · n), rfl⟩
    have k₀ : (0 : ℝ) < k n := Nat.cast_pos.2 (v n).k
    have r (F : Rules.Factor c.square) (e : F.width = k n) {t} (p : 0 ≤ t) (l : t ≤ R) : rk (x n (F.K (max t 0 • θ a.ξ (h n)))) = 1 - t * mass (θ a.ξ (h n)) / k n := by
      have := F.rk_K ((isProfile a.ξ (h n)).smul p)
      rw [e, mass_smul, max_eq_left (by nlinarith [mass_nonneg (isProfile a.ξ (h n))])] at this
      rw [(x n).rk_eq (alg _ _), max_eq_left p]; field_simp; linarith
    simp only [latticeCorank, Pi.sup_apply, hX, hY, ((x n).indep (alg _ _) (alg _ _) (ind ..)).rk_sup, r _ (P n).width.1 p.le le_rfl, r _ (P n).width.2 p'.le l', slabs]
    field_simp; ring

variable (c ℓ ε) in
def Agree (p q : ℝ × Stage) : Prop := ∀ (Ω : Lin) [Tensor Ω] [Complete Ω] (x : c.Valued Ω), c.IsRegular x → c.Free ℓ x →
  ((c.tripod p.2 (c.shift p.1 x)).rescale (exp p.1)).Close ε ((c.tripod q.2 (c.shift q.1 x)).rescale (exp q.1))

def Start.at (a : Start) (h : ℝ) (k : ℕ) : ℝ × Stage := (a.ξ, a.stage h k)

variable (c) in
theorem joint [Strips] [FormFamily c] (pos : 0 < ℓ) (p : 0 < ε) : ∃ j, ∀ a a' : Start, a.Good c ℓ j ε → a'.Good c ℓ j ε →
    ∀ᶠ h : ℝ × ℝ in 𝓝[>] 0 ×ˢ 𝓝[>] 0, ∀ᶠ k : ℕ × ℕ in atTop ×ˢ atTop, Agree c ℓ (5 * ε) (a.at h.1 k.1) (a'.at h.2 k.2) := by
  obtain ⟨j, strips⟩ := Strips.out p
  refine ⟨j, fun a a' good good' => ?_⟩
  obtain ⟨N, strips, N₀, l, l'⟩ := ((strips _ _ good.beyond good'.beyond).and ((eventually_gt_atTop 0).and
    ((eventually_ge_atTop (a.cuts.w + a.n * a.cuts.δ)).and (eventually_ge_atTop (a'.cuts.w + a'.n * a'.cuts.δ))))).exists
  let F : Filter ((ℝ × ℝ) × ℕ × ℕ) := (𝓝[>] 0 ×ˢ 𝓝[>] 0).curry (atTop ×ˢ atTop)
  have tend : Tendsto Prod.fst F (𝓝[>] 0 ×ˢ 𝓝[>] 0) := tendsto_fst.mono_left curry_le_prod
  have large (W : ℝ × ℝ → ℝ) : ∀ᶠ n in F, W n.1 ≤ n.2.1 ∧ W n.1 ≤ n.2.2 := eventually_curry_iff.2 <| .of_forall fun h =>
    have := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (W h); this.prod_mk this
  have positive : ∀ᶠ n in F, (0 < n.1.1 ∧ 0 < n.1.2) ∧ 0 < n.2.1 ∧ 0 < n.2.2 :=
    ((eventually_mem_nhdsWithin.prod_mk eventually_mem_nhdsWithin).prod_mk ((eventually_gt_atTop 0).prod_mk (eventually_gt_atTop 0))).filter_mono curry_le_prod
  suffices ∀ᶠ n in F, Agree c ℓ (5 * ε) (a.at n.1.1 n.2.1) (a'.at n.1.2 n.2.2) from eventually_curry_iff.1 this
  by_contra bad
  obtain ⟨I, 𝒰, f, t, bad⟩ : ∃ (I : Type) (𝒰 : Ultrafilter I) (f : I → (ℝ × ℝ) × ℕ × ℕ), Tendsto f 𝒰 F ∧ ∀ n,
      ¬Agree c ℓ (5 * ε) (a.at (f n).1.1 (f n).2.1) (a'.at (f n).1.2 (f n).2.2) ∧ (0 < (f n).1.1 ∧ 0 < (f n).1.2) ∧ 0 < (f n).2.1 ∧ 0 < (f n).2.2 := by
    have key {P} (h : ∃ᶠ n in F, P n) : ∃ 𝒰 : Ultrafilter (Subtype P), Tendsto (Subtype.val (p := P)) 𝒰 F :=
      have : (F.comap (Subtype.val (p := P))).NeBot := comap_neBot_iff_frequently.2 (by simpa using h)
      ⟨.of (F.comap Subtype.val), tendsto_comap.mono_left (Ultrafilter.of_le _)⟩
    obtain ⟨𝒰, t⟩ := key ((not_eventually.1 bad).and_eventually positive)
    exact ⟨_, 𝒰, _, t, fun n => n.2⟩
  have v n := good.valid (bad n).2.1.1 (bad n).2.2.1
  have v' n := good'.valid (bad n).2.1.2 (bad n).2.2.2
  replace bad n := (bad n).1
  simp only [Agree, not_forall] at bad
  choose Ω _ _ x reg free bad using bad
  choose S P P' back using fun n => exists_four c (v n).k (v' n).k
  let g : Germs c ℓ 𝒰 Ω :=
    { point := x, leg n := ![(P n).G, (P' n).G, (P' n).F, (P n).F], z := ![a.ξ, a'.ξ, a'.ξ, a.ξ], h n := ![(f n).1.1, (f n).1.2, (f n).1.2, (f n).1.1]
      pos, regular := reg, free
      isLeg n i := by fin_cases i; exacts [(P n).leg.2, (P' n).leg.2, (P' n).leg.1, (P n).leg.1]
      disjoint n i j e := by
        have d := (P n).disjoint; have d' := (P' n).disjoint
        have k {A B} (l : A ⊆ S n) (l' : B ⊆ (S n)ᶜ) : Disjoint A B := disjoint_compl_right.mono l l'
        obtain ⟨_, _⟩ := (P n).sub; obtain ⟨_, _⟩ := (P' n).sub
        fin_cases i <;> fin_cases j <;> dsimp <;> first
          | exact (e rfl).elim | with_reducible first | assumption | exact Disjoint.symm ‹_› | exact k ‹_› ‹_› | exact Disjoint.symm (k ‹_› ‹_›)
      h_pos n i := by fin_cases i; exacts [(v n).h, (v' n).h, (v' n).h, (v n).h]
      shrinks i := by
        have a := (tend.comp t).fst.mono_right nhdsWithin_le_nhds; have b := (tend.comp t).snd.mono_right nhdsWithin_le_nhds
        fin_cases i; exacts [a, b, b, a]
      wide W i := (t.eventually (large fun h => W ![h.1, h.2, h.2, h.1])).mono fun n l => by
        fin_cases i; exacts [l.1.trans (P n).width.2.ge, l.2.trans (P' n).width.2.ge, l.2.trans (P' n).width.1.ge, l.1.trans (P n).width.1.ge] }
  have (j i : Fin 4) : ∃ ψ, Admissible c ℓ (g.z j) (g.z i) 1 ψ ∧ (j = 0 ∧ i = 3 → ψ = a.profile) ∧ (j = 1 ∧ i = 2 → ψ = a'.profile) := by
    by_cases e : j = 0 ∧ i = 3
    · obtain ⟨rfl, rfl⟩ := e; exact ⟨_, good.admissible, by simp⟩
    by_cases e' : j = 1 ∧ i = 2
    · obtain ⟨rfl, rfl⟩ := e'; exact ⟨_, good'.admissible, by simp⟩
    exact (FormFamily.admissible _ _ pos).imp fun _ h => ⟨h, e.elim, e'.elim⟩
  choose χ adm χ₁ χ₂ using this
  obtain ⟨α, _, _, _, _, Λ, lies, e, family, ex, eu⟩ := FormFamily.out g χ N₀ fun j i _ => adm j i
  have floor n : g.floor (side N) n = g.x 3 (4 * N) n ⊔ g.x 0 N n ⊔ (g.x 2 (3 * N) n ⊔ g.x 1 (2 * N) n) := by
    rw [Germs.floor, show (Finset.univ : Finset (Fin 4)) = {3, 0, 2, 1} by decide]
    simp only [Finset.sup_insert, Finset.sup_singleton, sup_assoc, side]; norm_num
  have o i r n {T} (l : (g.leg n i).sites ⊆ T) : On T (g.x i r n) := (x n).on ((g.leg n i).alg_K _) ((g.leg n i).on_K' l)
  obtain ⟨s, H, sum, eq⟩ := exists_half a x P v l (by linarith : N ≤ 4 * N) ((t.eventually (large fun h => 4 * N * mass (θ a.ξ h.1))).mono fun _ h => h.1)
    (K₂ := g.x 2 (3 * N) ⊔ g.x 1 (2 * N)) (fun n => Class.sup _ (o 2 _ n (P' n).sub.1) (o 1 _ n (P' n).sub.2)) Λ
    (X := g.x 3) (Y := g.x 0) (U := fun t => g.D 0 3 (max t 0 • a.profile)) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) floor
  obtain ⟨s', H', sum', eq'⟩ := exists_half a' x P' v' (R' := 2 * N) (by linarith) (by linarith : 2 * N ≤ 3 * N)
    ((t.eventually (large fun h => 3 * N * mass (θ a'.ξ h.2))).mono fun _ h => h.2)
    (K₂ := g.x 3 (4 * N) ⊔ g.x 0 N) (fun n => (compl_compl (S n)).symm ▸ Class.sup _ (o 3 _ n (P n).sub.1) (o 0 _ n (P n).sub.2)) Λ
    (X := g.x 2) (Y := g.x 1) (U := fun t => g.D 1 2 (max t 0 • a'.profile)) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    fun n => (floor n).trans (sup_comm ..)
  replace ex i := funext (ex i)
  have C := strips family (ex 3 ▸ ex 0 ▸ sum) (ex 2 ▸ ex 1 ▸ sum')
  rw [ex, ex, ex, ex, funext fun t => eu 3 0 t (by decide), funext fun t => eu 2 1 t (by decide), χ₁ 0 3 ⟨rfl, rfl⟩, χ₂ 1 2 ⟨rfl, rfl⟩,
    show 4 * N ^ 2 = 4 * N * N by ring, show 6 * N ^ 2 = 3 * N * (2 * N) by ring] at C
  obtain ⟨n, C, eq, eq'⟩ := ((H.close Λ H' p (by simpa only [Slabs.map, one_mul] using C)).and (eq.and eq')).exists
  rw [eq, eq'] at C
  have := back n (x n) (ε := 5 * ε) (all_slabs c (a.stage (f n).1.1 (f n).2.1) a.ξ) (all_slabs c (a'.stage (f n).1.2 (f n).2.2) a'.ξ)
  rw [rough_slabs c _ _ (v n), rough_slabs c _ _ (v' n)] at this
  exact bad n (this (((v n).valid _).rescale (exp_pos _)) (((v' n).valid _).rescale (exp_pos _)) C)

end GaussianFoundations.Moduli.Germ.Stages
