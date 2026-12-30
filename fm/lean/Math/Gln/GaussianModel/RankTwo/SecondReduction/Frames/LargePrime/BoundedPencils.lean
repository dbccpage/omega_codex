import Gln.GaussianModel.RankTwo.SecondReduction.Frames.LargePrime.LineCollisions
import Gln.GaussianModel.RankTwo.SecondReduction.Frames.SemistableLattices.Main
import Gln.GaussianModel.RankTwo.SecondReduction.TwoPrimes.Ultrapower
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Gauss.Staircase
import Gln.GaussianModel.RankTwo.Square.FixedPointFunctions.Basic

noncomputable section
namespace RankTwoForms.Integers.Frames.Uniformiser
open GaussianFoundations GaussianFoundations.Galois Maass Planes Orbits ValuedField Filter Polynomial
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {Q : Width τ} {R : (τ → Qbar) → Prop} [PolyClosed R] [Q.Linear] {K : Lin} [Tensor K] [ValuedField K] {κ : Type} [Finite κ]
  {𝒜 : Ordinary Q R K} (t : Uniformiser 𝒜)

theorem dilate_apply (x k) : t.dilate κ x k = t.dilate Unit (𝒜.act (fun i => t.val i ^ Q.len (Finite.equivFin κ k : ℕ) i • 1) fun _ => x k) () := by
  classical
  have := Fintype.ofFinite κ
  have ent (j : ℕ) : Entries R fun i => Matrix.diagonal fun u : Fin (Q i) => t.val i ^ (u + Q i * j) :=
    Entries.diagonal_of (fun i n => t.val i ^ n) (fun i n => n ≤ (j + 1) * Q i) (.of_forall fun i u => by nlinarith [u.2])
      fun n l => t.powers ((Width.Linear.short.mul _).mono l)
  have key {κ : Type} [Fintype κ] (x k) : t.dilate κ x k =
      𝒜.act (fun i => .diagonal fun u => t.val i ^ (u + Q i * Finite.equivFin κ k : ℕ)) (fun _ => x k) () := by
    have e (i) (j : κ) (u v : Fin (Q i)) : (u + Q i * Finite.equivFin κ k : ℕ) = v + Q i * Finite.equivFin κ j ↔ k = j ∧ u = v := by
      simpa [Fin.ext_iff (a := finProdFinEquiv _)] using finProdFinEquiv.apply_eq_iff_eq (x := (Finite.equivFin κ k, u)) (y := (Finite.equivFin κ j, v))
    have c (i n m) : ((X ^ n).comp (C (t.val i) * X)).coeff m = if m = n then t.val i ^ n else 0 := by rw [comp_C_mul_X_coeff, coeff_X_pow]; grind
    simp only [dilate, Acts.oper_eq_blocks, c]
    simp [Acts.blocks, Matrix.submatrix]
    rw [Finset.sum_eq_single k (fun j _ n => .trans (congrArg (𝒜.act · _ ()) (funext fun i => Matrix.ext fun u v => by simp [mt (e i j u v).1 (n ·.1.symm)]))
      congr($𝒜.act_zero (fun _ => x j) ())) (by simp)]
    refine congrArg (𝒜.act · _ ()) ?_
    ext i u v; simp [Matrix.diagonal_apply]; grind
  rw [key, key, ← Lin.Map.mul_apply, ← 𝒜.act_mul (ent _) (.scalar (t.powers (Q.short_len _)))]
  have z : (Finite.equivFin Unit () : ℕ) = 0 := by simpa using (Finite.equivFin Unit ()).2
  refine congrArg (𝒜.act · _ ()) ?_
  ext i u v; simp [Matrix.diagonal_apply, Matrix.one_apply, z, Q.len_nat, pow_add, mul_comm]

theorem lattice_eq : t.lattice κ = .inter fun k => (twist (Finite.equivFin κ k : ℕ) (t.lattice Unit)).comap (.pull fun _ => k) := by
  have e (j : ℕ) : twist j (t.lattice Unit) = (t.dilate Unit).act ((𝒜.act fun i => t.val i ^ Q.len j i • 1).act (ball 0)) := by
    rw [t.act_ball j.cast_nonneg, ValuedField.act_ball, lattice]
  have d : t.dilate κ = .comp (.ofMat (.pull (·, ()))) (.tuple fun k =>
      (t.dilate Unit).comp ((𝒜.act fun i => t.val i ^ Q.len (Finite.equivFin κ k : ℕ) i • 1).comp (.ofMat (.pull fun _ => k)))) := by
    ext x k; rw [t.dilate_apply x k]; simp [Function.comp_def]
  ext y
  simp only [Lin.Sub.mem_inter, Lin.Sub.mem_comap, e, mem_act, exists_exists_and_eq_and]
  rw [lattice, mem_act, d]
  refine ⟨fun ⟨x, m, h⟩ k => ⟨_, mem_ball_iff.1 m k, by simp [← h, funext_iff, Function.comp_def]⟩, fun h => ?_⟩
  choose x m h using h
  exact ⟨(x · ()), mem_ball_iff.2 m, funext fun k => by simpa [Function.comp_def] using congrFun (h k) ()⟩

theorem eq_lattice {M} (h : Gauss.IsStaircase (𝒜.polys Unit) M) : M = t.lattice Unit := by
  have s : Gauss.IsStaircase (𝒜.polys Unit) (t.lattice Unit) := fun a => by
    rcases le_total a 0 with z | z
    · exact ⟨by grw [𝒜.polys_mono z]; simp, le_sup_of_le_right (t.lattice_le.trans (ball_le_ball z))⟩
    constructor
    · rcases le_total a (Nat.card Unit) with l | l
      exacts [(twist_lat a _).ge.trans (t.twist_polys_le z l), inf_le_right.trans ((ball_le_ball l).trans t.ball_le_lattice)]
    · rw [lattice, ← lat_polys_sup_deep (𝒜 := 𝒜) a, act_sup]
      refine sup_le_sup (span_le_iff.1 ?_) (t.act_deep_le z)
      rw [span_act, span_lat]
      exact Lin.Map.image_le_iff.2 fun x m => Lin.Map.mem_preimage.2
        (𝒜.oper_mem_of_le t.isOper (fun i p => by simpa using Acts.degree_affine_le (t.val i) 0 p) z m)
  have le {M N} (h : Gauss.IsStaircase (𝒜.polys Unit) M) (k : Gauss.IsStaircase (𝒜.polys Unit) N) : M ≤ N :=
    Gauss.staircase_le (C := (𝒜.polys Unit ·)) (fun _ _ l => 𝒜.polys_mono (mod_cast l)) (by simp) (𝒜.polys_eq_top (by simp)) (h · |>.2) (k · |>.1)
  exact (le h s).antisymm (le s h)

end RankTwoForms.Integers.Frames.Uniformiser

namespace RankTwoForms.Integers.HugePrime
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points Frames ValuedField Filter
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Theta L} {Q : Square Θ} [Q.Crossings] {W : AllFields τ L}
  (Φ : HugePrime Q W) {ι κ : Type} [Finite ι] [Finite κ] {T : Set Site}

abbrev finite : Class Φ.Star := Φ.bounded.toClass ⊓ finitary

variable {Φ}

theorem finite_perm (g) {X : Φ.Star.Sub ι} (h : Φ.finite X) : Φ.finite (perm g X) := ⟨Φ.bounded.perm_mem g h.1, finitary_perm g h.2⟩

theorem exists_finite_lies_of_submoduleClass {M : Φ.Star.Mod ι} : Φ.finite.mods M → ∃ S : Set Site, S.Finite ∧ Lies S M := by
  rintro ⟨_, _, t, R, ⟨-, S, s, o⟩, rfl, -⟩
  exact ⟨S, s, Class.relImage _ (lies_sub.2 o) (Class.inter _ fun _ => Class.comap _ (lies_ball ..))⟩

variable [Φ.Bounds]

theorem modOver_bounded_of_submoduleClass {M : Φ.Star.Mod ι} : Φ.finite.mods M → ModOver Φ.bounded M := by
  rintro ⟨_, _, t, R, ⟨b, -⟩, rfl, -⟩
  exact Class.relImage _ (ModOver.sub b) (Class.inter _ fun _ => Class.comap _ (Bounds.isValued.modOver_ball _))

theorem solvable [HasCopies L] {B : Φ.Star.Mod κ} {J} (c : T.Countable) (b : ModOver Φ.bounded B) (o : Lies T B) (l : B ≤ ball 0) (j : Φ.finite J) :
    Solvable Φ.finite.mods T B J := fun α _ X r r' δ k x r0 lt k0 d0 h => by
  obtain ⟨j, U, u, oJ⟩ := j
  choose S s oX using fun a => exists_finite_lies_of_submoduleClass (x a).1
  have f := u.union (Set.finite_iUnion s)
  obtain ⟨M, m, le, h, t, R⟩ := PencilOver.exists_semistable ⟨c, j, ⟨b, o, l.within⟩, fun a => ⟨modOver_bounded_of_submoduleClass (x a).1, (x a).2.1, (x a).2.2.within⟩⟩ h
    f.countable (On.inr (On.inl oJ)) (fun a => Lies.inr (Lies.mono (oX a) (Set.subset_iUnion S a))) r0 lt k0 d0
  refine ⟨M, fun a => ⟨?_, (m.terms a).2.1, le a⟩, h⟩
  obtain ⟨R, b, o, e⟩ := R a
  exact e ▸ Class.relImage _ (Class.submoduleClass_sub (P := Φ.finite) ⟨b, _, f.insert t, o⟩) (Class.submoduleClass_ball 0)

theorem bounded_lim_const {X : L.Sub ι} (b : Bdl X) : Φ.bounded (Φ.toFar.limit.lim fun _ => X) := by
  rw [Φ.toFar_lim]; exact Bounds.of_ht fun _ => ⟨b, le_rfl⟩

section
variable {Ψ : Frame W (.N τ)} (P : Φ.toFar.PrimePolys Ψ)

theorem finite_oper {T} (a : IsOper Adm T) : Φ.finite (Φ.toFar.limit.lim fun _ => (Ψ.oper ι κ T).graph) :=
  ⟨bounded_lim_const (Ψ.bdl_hasMap_oper a), _, Ψ.finite, Φ.toFar.limit.on_lim (X := fun _ => (Ψ.oper ι κ T).graph) (.of_forall fun _ => Ψ.on_oper a)⟩

theorem finite_cut (a) : Φ.finite.HasMap (P.toActs.cut κ a) := by rw [Class.HasMap, P.graph_cut]; exact finite_oper (.jet .zero _)

theorem finite_zeros {D : ℕ →₀ ℝ} (z : 0 ≤ D) (k : ℕ) : Φ.finite (P.scaled.zeros κ D k) := by
  refine Class.HasMap.preimage ?_ (Class.bot _)
  rw [Class.HasMap, P.scaled_c, P.graph_rem k (z k)]; exact finite_oper (IsMonic.root (Q := .N τ) (.adm k) (z k)).rem

theorem modOver_lattice : ModOver Φ.bounded (P.scaled.lattice κ) := by
  obtain ⟨_, -, -, ⟨β⟩⟩ := Bounds.generator (Φ := Φ) (C := Ψ.polys Unit) (d := 1) 0 (fun _ _ => Ψ.polys_mono)
    (fun _ => ⟨Ψ.neutral_polys, (Ψ.on_oper (.jet .zero _)).image (Class.top _)⟩) (fun t l => bot_unique ((Ψ.polys_mono l.le).trans Ψ.polys_zero.le))
    (Ψ.polys_eq_top (by simp)) Set.countable_empty Ψ.finite.countable (by simp)
  have e (t) : Φ.diag (Φ.old (Ψ.polys Unit t)) = P.toActs.polys Unit t := by
    have : P.toActs.cut Unit t = (Φ.diag.comp Φ.baseSubspaceEmb).onMap (Ψ.cut Unit t) := Lin.Map.graph_injective <| by
      rw [← Hom.map_graph, P.graph_cut, Φ.toFar_diag fun _ => (Ψ.cut Unit t).graph]; exact congrArg (Φ.diag ·) (Φ.baseSubspaceEmb_apply _).symm
    rw [Acts.polys, Acts.polys, this, Lin.Map.range, Lin.Map.range, ← (Φ.diag.comp Φ.baseSubspaceEmb).map_top, ← Hom.map_image]
    exact congrArg (Φ.diag ·) (Φ.baseSubspaceEmb_apply _).symm
  have b := P.scaled.eq_lattice (M := (β.map 0).act (ball 0)) fun t => e t ▸ β.staircase t (by simp)
  rw [Uniformiser.lattice_eq, ← b]
  exact Class.inter _ fun _ => Class.comap _ (Bounds.isValued.twist _ (ModOver.act (β.bounded 0) ModOver.ball_zero))

end

variable {Y : Coordinate W} [Q.HasMembers Y]

theorem bounded_member (g m) (u : Cls := 0) : Φ.bounded (Φ.toFar.member Y.toRules (fun i => .ofPoint g (Φ.toFar.p i).leg 1 u) m) := by
  have e (p : RayPrime) : Y.fn (.mirror ⟨g, u⟩) m.mirror (0 + p.frob) = Y.member (.ofPoint g p.leg 1 u) m := by
    rw [← Square.HasMembers.mirror_fn Y _ m Q, zero_add, RayPrime.frob, Square.HasMembers.mirror_fn_position Y _ m Q]
  have h := Bounds.far (Φ := Φ) 0 (Square.HasMembers.isFn (Q := Q) (Y := Y) (.mirror ⟨g, u⟩) m.mirror).toIsFn
  rw [HugePrime.far, funext fun i => e (Φ.p i)] at h
  exact (congrArg (Φ.bounded ·) (Φ.toFar_limit_lim_eq fun p => Y.member (.ofPoint g p.leg 1 u) m)).mpr h

theorem bounded_ground {Ω : Lin} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {R : S.Realises Y} {f} (E : Φ.toFar.Embeds R f) (X : S.const.lin.Sub ι) :
    Φ.bounded (f X) := by
  simpa using PartialFieldEmb.mem_of_adjoin ((f.compPartialFieldEmb S.const.toLin).restrict R.const_eq.ge) (M := Φ.bounded)
    (fun X h => show Φ.bounded (f (S.const.toLin X)) from E.base h ▸ bounded_lim_const (R.neutral h).1)
    (fun x => show Φ.bounded (f (S.const.toLin (S.value x.1.g x.2 x.1.sheet))) by rw [E.value _ _ x.1.sheet]; exact bounded_member x.1.g x.2 _) (R.const_eq.le (S.const.incl_mem X))

end RankTwoForms.Integers.HugePrime
