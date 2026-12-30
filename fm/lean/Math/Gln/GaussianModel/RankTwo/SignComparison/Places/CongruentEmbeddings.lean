import Gln.GaussianModel.RankTwo.SignComparison.Places.DirectIntegralTests
import Gln.GaussianModel.RankTwo.SignComparison.Places.Covers

noncomputable section
namespace RankTwoForms.Same.Places
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Arithmetic Lin.Sub Filter Topology ValuedField MeasureTheory

variable {L K K' : Lin} [World L] {Θ : Integers.Theta L} (C : Closure Θ) [Tensor K] [ValuedField K] [Tensor K'] [ValuedField K'] {ι κ μ : Type} [Finite ι] [Finite κ]
  [Finite μ] {θ θ' : ℝ} {A B : L.Sub κ}

variable (K) in
structure Pair where
  (α β : PartialFieldEmb C.field K)
  j : PartialFieldEmb C.field K.Res
  red_fst {ι : Type} [Finite ι] {X : L.Sub ι} : C.field X → red (α X) = j X
  near {ι : Type} [Finite ι] {X : L.Sub ι} : C.field X → ∀ ε > 0, ∃ h > 0, ∀ s : LogLeg, s.2.2 = 0 →
    distMod (s.1.exp * h) (α (C.move s 1 X)) (β (C.move s 1 X)) ≤ ε

namespace Pair
variable {C} (P : Pair K C) (P' : Pair K' C)

theorem exists_depth (b : C.field B) {ε} (e : 0 < ε) : ∃ h > 0, distMod h (P.α B) (P.β B) ≤ ε :=
  (P.near b ε e).imp fun _ h => ⟨h.1, by simpa [C.move_zero _ b, C.gal.one_apply b] using h.2 0 rfl⟩

theorem red_snd (b : C.field B) : red (P.β B) = P.j B := (Eq.trans · (P.red_fst b)) <| Eq.symm <| eq_of_forall_dist_le fun _ e =>
  let ⟨_, p, l⟩ := P.exists_depth b e; (dist_red_le_distMod _ _ p).trans l

theorem tendsto (b : C.field B) (p : 0 < θ) : Tendsto (fun s => dist (redMod θ (P.α (C.move (s, 0) 1 B))) (redMod θ (P.β (C.move (s, 0) 1 B)))) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε e => ?_
  obtain ⟨h, q, l⟩ := P.near b _ (half_pos e)
  filter_upwards [(Real.tendsto_exp_atTop.atTop_mul_const q).eventually_ge_atTop θ] with s k
  simpa [distMod_eq_dist _ _ p] using ((distMod_mono _ _ k p).trans (l (s, 0) rfl)).trans_lt (half_lt_self e)

def swap : Pair K C := ⟨P.β, P.α, P.j, P.red_snd, fun b => by simpa only [distMod_comm (P.β _)] using P.near b⟩

def conj (g : C.G) : Pair K C where
  α := P.α.comp (C.gal g) fun _ _ _ => C.gal.mem g
  β := P.β.comp (C.gal g) fun _ _ _ => C.gal.mem g
  j := P.j.comp (C.gal g) fun _ _ _ => C.gal.mem g
  red_fst b := P.red_fst (C.gal.mem g b)
  near b := by simpa +contextual only [PartialFieldEmb.comp_apply, fun s z => move_comm C s g b z] using P.near (C.gal.mem g b)

def move (t : LogLeg) : Pair K C where
  α := P.α.comp (C.move t 1) fun _ _ _ => C.move_mem _ _
  β := P.β.comp (C.move t 1) fun _ _ _ => C.move_mem _ _
  j := P.j.comp (C.move t 1) fun _ _ _ => C.move_mem _ _
  red_fst b := P.red_fst (C.move_mem _ _ b)
  near b := by simpa +contextual only [PartialFieldEmb.comp_apply, move_swap C _ t b] using P.near (C.move_mem t 1 b)

def Agree (θ θ' : ℝ) (F F' : SubField L) : Prop := ∀ ⦃κ ι μ : Type⦄ [Finite κ] [Finite ι] [Finite μ] (f : Mat κ ι) (m : Mat ι μ) ⦃A B⦄, F A → F' B →
  test θ m ((P.α A ⊓ P.β B).map f) = test θ' m ((P'.α A ⊓ P'.β B).map f)

variable {P P'} in
theorem Agree.swap {F F'} (h : P.Agree P' θ θ' F F') : P.swap.Agree P'.swap θ θ' F' F := fun _ _ _ _ _ _ f m _ _ a b => by
  rw [inf_comm, inf_comm (P'.swap.α _)]; exact h f m b a

variable [Large L] [Sheaves L] [Places L]

theorem exists_label (a : C.field A) (b : C.field B) (f : Mat κ ι) (m : Mat ι μ) : ∃ (Z : Flow) (N : Cover Θ Z) (ν : Measure N.ker) (_ : IsProbabilityMeasure ν) (c : N.ker → L.Sub κ),
    Continuous c ∧ (∀ t, ∃ g, c t = C.gal g B) ∧ (∃ t, c t = B ∧ ∀ U ∈ 𝓝 t, 0 < ν U) ∧ ∀ V, MeasurableSet V → ∃ E, C.field E ∧ (V = .univ → E = ⊥) ∧
      ∀ s, ∃ R, Θ.field R ∧ ∀ {K : Lin} [Tensor K] [ValuedField K] (P : Pair K C), ∀ θ > 0,
        exc ((redMod θ ((P.α A ⊓ P.β R).map f)).map m) (redMod θ (P.β (C.move (s, 0) 1 E))) = ∫ t in V, test θ m ((P.α A ⊓ P.β (c t)).map f) ∂ν := by
  obtain ⟨Z, N, π, sub, y⟩ := exists_cover C b
  obtain ⟨⟨_, ca, oa⟩, _, cb, ob⟩ := And.intro (exists_on A) (exists_on B)
  obtain ⟨u, T, d, n⟩ := (Theory.out L).exists_normal N.galExt (Integers.rich Θ.constants_le) (ca.union cb)
  replace oa : On Tᶜ A := On.compl (On.inl oa) d.symm
  replace ob : On Tᶜ B := On.compl (On.inr ob) d.symm
  obtain ⟨t, -, heavy⟩ := exists_mem_forall_mem_nhdsWithin_pos_measure (μ := u.law) (s := .univ) (by simp)
  have le := sub.le
  have y' := N.act.mem t.1⁻¹ y
  have gal (t : N.ker) : ∃ g, ∀ {X : L.Sub κ}, N.field X → N.galExt t X = C.gal g X := (sub.range.ge t.2).imp fun g e X x => by rw [sub.gal g x, e]; rfl
  have mem : u.In C.field.toClass := fun V => le (n.mem V)
  refine ⟨Z, N, u.law, inferInstance, _, N.galExt.continuous y', fun g => (gal (t⁻¹ * g)).imp fun _ e => (N.act.apply_apply _ _ y).trans (e y),
    ⟨t, by simp [N.act.apply_apply _ _ y, N.act.one_apply y], by simpa using heavy⟩, fun V v => ⟨(u Vᶜ).pow μ, C.field.pow (mem _), by rintro rfl; simp, fun s => ?_⟩⟩
  obtain ⟨w, e⟩ : ∃ w, ∀ {X : L.Sub κ}, N.field X → N.act w X = C.move (-(s, 0)) 1 X := ⟨_, fun m => sub.act (-(s, 0)) 1 m rfl⟩
  have z := N.act.mem w y'
  have o := N.act.on w y' (N.act.on _ y ob)
  have h := Label.hasIntegral_of_continuous (N.galExt.continuous z) n.on fun g => N.act.on _ z o
  have r := ((Theory.out L).normalFacts (Integers.rich Θ.constants_le) n).direct_image z o
  refine ⟨C.move (s, 0) 1 _, (C.move_base (s, 0) 1 r).trans (C.act_base _ r) ▸ Θ.cover.act.mem _ r, fun {K} _ _ P θ p => ?_⟩
  let x {K : Lin} [Tensor K] (γ : PartialFieldEmb C.field K) :=
    PPoint.Extends.toFound (x := (γ.comp (C.move (s, 0) 1) fun _ _ _ => C.move_mem _ _).toPPoint) (σ := γ.comp (C.move (s, 0) 1) fun _ _ _ => C.move_mem _ _) ⟨le_rfl, fun _ => rfl⟩
  replace h := (h.value (x P.β) C.field.closed mem fun g => le (N.galExt.mem g z)).congr (B := fun g => P.β (N.galExt g (N.act t.1⁻¹ B))) fun g => by
    obtain ⟨k, q⟩ := gal g
    refine congrArg (P.β ·) (?_ : C.move (s, 0) 1 _ = _)
    rw [q z, q y', ← move_comm C (s, 0) _ (le z), e y', C.move_move (-(s, 0)) _ _ _ (le y'), neg_add_cancel, mul_one, C.move_zero _ (le y'), C.gal.one_apply (le y')]
  rw [PHom.map_pow _ (mem _), PHom.map_pow _ (C.move_mem _ _ (mem _))]
  exact test_setIntegral m (((Label.hasIntegral_on (S := T) (fun V => P.β.on (C.move_mem _ _ (mem V)) ((C.move (s, 0) 1).on (mem V) (n.on V))) (P.α.on a oa)).inf h).map f)
    (v := u.value (x P.j) mem) (fun V => P.red_snd (C.move_mem _ _ (mem V))) p v

variable {P P'}

theorem Agree.algebraic (h : P.Agree P' θ θ' C.field Θ.field) (p : 0 < θ) (p' : 0 < θ') : P.Agree P' θ θ' C.field C.field := by
  intro κ ι μ _ _ _ f m A B a b
  obtain ⟨Z, N, ν, _, c, cont, gal, ⟨t, rfl, heavy⟩, label⟩ := exists_label a b f m
  have k {K : Lin} [Tensor K] [ValuedField K] (P : Pair K C) {θ} (p : 0 < θ) : Continuous fun t => test θ m ((P.α A ⊓ P.β (c t)).map f) := by
    have := P.β.continuous (fun s => (gal s).elim fun g e => e ▸ C.gal.mem g b) cont
    exact continuous_test _ p (by fun_prop)
  have int {g : N.ker → ℝ} (c : Continuous g) : Integrable g ν := c.integrable_of_hasCompactSupport (.of_compactSpace _)
  by_contra ne
  refine (heavy _ ((isOpen_ne_fun (k P p) (k P' p')).mem_nhds ne)).ne' ((int (k P p)).ae_eq_of_forall_setIntegral_eq _ _ (int (k P' p')) fun V v _ => ?_)
  obtain ⟨E, e, -, R⟩ := label V v
  choose R r eq using R
  have lim {K : Lin} [Tensor K] [ValuedField K] (P : Pair K C) {θ} (p : 0 < θ) : Tendsto (fun s => test θ (m.comp .fst + .snd)
      ((P.α (A.prod (C.move (s, 0) 1 E)) ⊓ P.β ((R s).comap .fst)).map (.pair (f.comp .fst) .snd)) - rk E) atTop (𝓝 (∫ t in V, test θ m ((P.α A ⊓ P.β (c t)).map f) ∂ν)) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun s => ?_) (P.tendsto e p))
    have e' := C.move_mem (s, 0) 1 e
    have split (X Y : K.Sub κ) (Z : K.Sub μ) : (X.prod Z ⊓ Y.comap .fst).map (.pair (f.comp .fst) .snd) = ((X ⊓ Y).map f).prod Z := by
      ext z
      simp only [Lin.Sub.mem_map, Lin.Sub.mem_inf, Lin.Sub.mem_prod, Lin.Sub.mem_comap]
      constructor
      · rintro ⟨x, h, rfl⟩; exact ⟨⟨_, ⟨h.1.1, by simpa using h.2⟩, by simp⟩, by simpa using h.1.2⟩
      · rintro ⟨⟨x, h, e⟩, k⟩; exact ⟨Sum.elim x fun i => z (.inr i), ⟨⟨h.1, k⟩, by simpa using h.2⟩, by ext (i | i) <;> simp [e]⟩
    rw [← eq s P θ p, P.α.map_prod a e', P.β.map_comap _ (C.le (r s)), split, test_eq_rk _ _ p, Lax.map_prod, map_prod_comp_add, exc, (redMod θ).rk_eq, P.β.rk_eq e',
      (C.move (s, 0) 1).rk_eq e, dist_sub_right]
    exact (abs_rk_sub_le ..).trans ((dist_sup_sup ..).trans (by simp))
  exact tendsto_nhds_unique (lim P p) ((lim P' p').congr fun s => by rw [h _ _ (C.field.toClass.prod a (C.move_mem (s, 0) 1 e)) (Θ.field.comap (r s))])

theorem Agree.all (h : P.Agree P' θ θ' Θ.field Θ.field) (p : 0 < θ) (p' : 0 < θ') (i : ∀ g, (P.conj g).Agree P θ θ C.field C.field)
    (i' : ∀ g, (P'.conj g).Agree P' θ' θ' C.field C.field) : P.Agree P' θ θ' C.field C.field := by
  suffices k : P.Agree P' θ θ' Θ.field C.field from (k.swap.algebraic p p').swap
  intro κ ι μ _ _ _ f m A B a b
  obtain ⟨Z, N, ν, _, c, -, gal, -, label⟩ := exists_label (C.le a) b f m
  obtain ⟨E, -, e, R⟩ := label _ .univ
  obtain ⟨R, r, eq⟩ := R 0
  have k {K : Lin} [Tensor K] [ValuedField K] (P : Pair K C) {θ} (p : 0 < θ) (i : ∀ g, (P.conj g).Agree P θ θ C.field C.field) :
      test θ m ((P.α A ⊓ P.β R).map f) = test θ m ((P.α A ⊓ P.β B).map f) := by
    have same t : test θ m ((P.α A ⊓ P.β (c t)).map f) = test θ m ((P.α A ⊓ P.β B).map f) :=
      (gal t).elim fun g e => by simpa only [conj, PartialFieldEmb.comp_apply, C.gal.fixes g a, e] using i g f m (C.le a) b
    rw [test_eq_rk _ _ p]; simpa [e rfl, same] using eq P θ p
  rw [← k P p i, ← k P' p' i', h f m a r]

end Pair
end RankTwoForms.Same.Places
