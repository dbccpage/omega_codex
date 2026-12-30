import Gln.Reciprocity.FontaineMazur.Local.Lattice.DigitReadings
import Gln.Reciprocity.FontaineMazur.FineMarks.ApproximateSubgroup.AlmostHomomorphismAction

noncomputable section

open Real FontaineMazurTheory.Fine FontaineMazurTheory.Fine.Scale FontaineMazurTheory.Traces

namespace FontaineMazurTheory.Local.Lattice

variable {I ι κ μ τ : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype τ] {S : Scale I} {Ω : I → Type} {M : I → ℕ}
  [∀ i, NeZero (M i)]

def leftAct {M : ℕ} (a : Matrix κ ι ℂ) (m : Matrix ι τ (RealDigits M)) : Matrix κ τ (RealDigits M) :=
  (a * m.map realLift).map (realDigits M)

variable (S) in
def MildEntries (a : I → Matrix κ ι ℂ) : Prop := ∀ j l, Mild S fun i => ‖a i j l‖

variable (S) in
def ReadsReal (m : ∀ i, Ω i → Matrix ι τ (RealDigits (M i))) (n : ∀ i, Ω i → Matrix ι τ ℂ) : Prop :=
  ∀ j l, Null S M fun i x => realLift (m i x j l) - n i x j l

variable {m m' : ∀ i, Ω i → Matrix ι τ (RealDigits (M i))} {n n' : ∀ i, Ω i → Matrix ι τ ℂ} {a a' : I → Matrix κ ι ℂ}
  {b : I → Matrix μ κ ℂ}

theorem mildEntries_const (a : Matrix κ ι ℂ) : MildEntries S fun _ => a := fun _ _ => mild_const _

theorem MildEntries.add (h : MildEntries S a) (k : MildEntries S a') : MildEntries S fun i => a i + a' i :=
  fun j l => ((h j l).add (k j l)).mono fun _ => norm_add_le ..

theorem MildEntries.mul (k : MildEntries S b) (h : MildEntries S a) : MildEntries S fun i => b i * a i := fun j l =>
  (mild_sum .univ fun t => (k j t).mul (h t l)).mono fun _ => norm_sum_le_of_le _ fun _ _ => norm_mul_le ..

theorem readsReal (m : ∀ i, Ω i → Matrix ι τ (RealDigits (M i))) : ReadsReal S m fun i x => (m i x).map realLift :=
  fun _ _ => (mild_const 0).null (by simp)

theorem ReadsReal.add (h : ReadsReal S m n) (k : ReadsReal S m' n') :
    ReadsReal S (fun i x => m i x + m' i x) fun i x => n i x + n' i x := fun j l =>
  (((h j l).add (k j l)).add (null_realLift_add (m · · j l) (m' · · j l))).of_eq fun _ _ => by simp only [Matrix.add_apply]; ring

theorem norm_mul_realLift_le {M : ℕ} [NeZero M] (a : Matrix κ ι ℂ) (m : Matrix ι τ (RealDigits M)) (j l) :
    ‖(a * m.map realLift) j l‖ ≤ ∑ t, ‖a j t‖ * 2 :=
  norm_sum_le_of_le _ fun _ _ => norm_mul_le_of_le le_rfl (norm_realLift_le _)

theorem ReadsReal.leftAct (h : ReadsReal S m n) (ha : MildEntries S a) :
    ReadsReal S (fun i x => leftAct (a i) (m i x)) fun i x => a i * n i x := fun j l =>
  (((mild_sum .univ fun t => (ha j t).mul (mild_const 2)).null_realLift fun i x => norm_mul_realLift_le (a i) (m i x) j l).add
    (null_sum .univ fun t => (h t l).mul (ha j t))).of_eq fun _ _ => by simp [Lattice.leftAct, Matrix.mul_apply, mul_sub]

theorem ReadsReal.close (h : ReadsReal S m n) (k : ReadsReal S m' n') (eq : ∀ i x, n i x = n' i x) : S.Close m m' :=
  ⟨fewValues_pi fun j => fewValues_pi fun l => by simpa only [eq, sub_sub_sub_cancel_right, realDigits_sub, Matrix.sub_apply] using ((h j l).sub (k j l)).smallRange_realDigits⟩

theorem MildEntries.isAlmostHom (h : MildEntries S a) : S.IsAlmostHom fun i => leftAct (τ := τ) (M := M i) (a i) :=
  ⟨(((readsReal _).add (readsReal _)).leftAct h).close (((readsReal _).leftAct h).add ((readsReal _).leftAct h))
    fun _ _ => Matrix.mul_add ..⟩

instance moderate_matrices {A : I → Type} [S.Moderate A] : S.Moderate fun i => Matrix ι τ (A i) :=
  inferInstanceAs (S.Moderate fun i => ι → τ → A i)

variable {P : I → Points} {β : ∀ i, (P i).Pairing} [∀ i, (β i).IsLocal] (E : Elements S β)

def leftMap (a : I → Matrix κ ι ℂ) :
    (E.El fun i => Matrix ι τ (RealDigits (M i))) →+ E.El fun i => Matrix κ τ (RealDigits (M i)) := E.inducedElementHom fun i => leftAct (a i)

variable [S.Moderate fun i => ZMod (M i)] (z : E.El fun i => Matrix ι τ (RealDigits (M i)))

instance : E.IsDefHom (leftMap (τ := τ) (M := M) E a) := by unfold leftMap; infer_instance

theorem leftMap_leftMap (k : MildEntries S b) (h : MildEntries S a) : leftMap E b (leftMap E a z) = leftMap E (fun i => b i * a i) z := by
  rw [leftMap, leftMap, E.inducedElementHom_comp k.isAlmostHom h.isAlmostHom, leftMap, E.almostHomMap_congr_of_close (k.mul h).isAlmostHom
    (((readsReal _).leftAct (k.mul h)).close (((readsReal _).leftAct h).leftAct k) fun _ _ => Matrix.mul_assoc ..)]

theorem leftMap_add (h : MildEntries S a) (k : MildEntries S a') : leftMap E (fun i => a i + a' i) z = leftMap E a z + leftMap E a' z := by
  rw [leftMap, E.almostHomMap_congr_of_close (h.add k).isAlmostHom (((readsReal _).leftAct (h.add k)).close
    (((readsReal _).leftAct h).add ((readsReal _).leftAct k)) fun _ _ => Matrix.add_mul ..)]
  exact E.almostHomMap_add h.isAlmostHom k.isAlmostHom z

@[simp] theorem leftMap_one [DecidableEq ι] : leftMap E (fun _ => 1) z = z := by
  have (i : I) : leftAct (τ := τ) (M := M i) (1 : Matrix ι ι ℂ) = fun m => m := funext fun m => Matrix.ext (by simp [leftAct])
  simp only [leftMap, this, E.inducedElementHom_id]

theorem leftMap_eq_zero (tiny : ∀ j l, Mild S fun i => M i * ‖a i j l‖) : leftMap E a z = 0 := by
  rw [leftMap, E.almostHomMap_eq_zero_of_fewValues, AddMonoidHom.zero_apply]
  refine fewValues_pi fun j => fewValues_pi fun l => ((mild_sum .univ fun t => (tiny j t).mul (mild_const 2)).null (M := M) fun i m => ?_).smallRange_realDigits
  simp only [mul_assoc, ← Finset.mul_sum]
  gcongr; exact norm_mul_realLift_le ..

variable (τ M) in
def leftHom [DecidableEq ι] : Matrix ι ι ℂ →+* AddMonoid.End (E.El fun i => Matrix ι τ (RealDigits (M i))) where
  toFun a := leftMap E fun _ => a
  map_one' := AddMonoidHom.ext fun z => leftMap_one E z
  map_mul' a b := AddMonoidHom.ext fun z => (leftMap_leftMap E z (mildEntries_const a) (mildEntries_const b)).symm
  map_zero' := AddMonoidHom.ext fun z => leftMap_eq_zero E z fun _ _ => (mild_const 0).mono (by simp)
  map_add' a b := AddMonoidHom.ext fun z => leftMap_add E z (mildEntries_const a) (mildEntries_const b)

theorem rank_leftMap_le (a : Matrix κ ι ℂ) :
    E.rank (leftMap (τ := τ) (M := M) E fun _ => a) ≤ E.value fun i => Fintype.card τ * a.rank * (2 * log (M i)) := by
  classical
  obtain ⟨b, c, eq⟩ : ∃ (b : Matrix κ (Fin a.rank) ℂ) (c : Matrix (Fin a.rank) ι ℂ), b * c = a := by
    let e : LinearMap.range a.mulVecLin ≃ₗ[ℂ] Fin a.rank → ℂ := (Module.finBasis ℂ _).equivFun
    refine ⟨LinearMap.toMatrix' (Submodule.subtype _ ∘ₗ e.symm.toLinearMap), LinearMap.toMatrix' (e.toLinearMap ∘ₗ a.mulVecLin.rangeRestrict), ?_⟩
    rw [← LinearMap.toMatrix'_comp]; ext; simp
  refine (E.dim_le_of_surjOn ⊤ (AddMonoidHom.range _) (leftMap (τ := τ) (M := M) E fun _ => b) ?_).trans ?_
  · rintro _ ⟨z, rfl⟩
    exact ⟨leftMap E (fun _ => c) z, trivial, by rw [leftMap_leftMap E z (mildEntries_const _) (mildEntries_const _), eq]⟩
  · rw [E.dim_top]
    refine E.value_mono fun i => ?_
    change log (Nat.card (Fin _ → τ → _)) ≤ _
    simp [← sq]; linarith

theorem almostHomMap_act [DecidableEq ι] {R : I → Type} [∀ i, CommRing (R i)] [∀ i, Finite (R i)] [S.Moderate R] {a : ∀ i, Mat ι (R i)}
    (h : MildMat S a) (m) (z : E.El fun i => Matrix ι ι (RealDigits (M i))) :
    E.inducedElementHom (fun i => act (M := M i) (a i) 1) (E.pair m z) =
      E.pair (E.map (fun i => .mulLeft ((a i).map Prod.fst)) m) (leftMap E (fun i => (a i).map Prod.snd) z) := by
  have hom := isAlmostHom_act (M := M) h mildMat_one
  refine E.prod_ext ?_ ?_
  · rw [E.fst_pair, ← E.fst_map, E.map_almostHomMap hom]
    conv_rhs => rw [← E.fst_pair m z, ← E.fst_map, ← E.comp_map, ← E.almostHomMap_hom_eq_map]
    congr; funext i p; simp [act_fst]
  · rw [E.snd_pair, ← E.snd_map, E.map_almostHomMap hom]
    conv_rhs => rw [← E.snd_pair m z, ← E.snd_map, leftMap, E.almostHomMap_map (MildEntries.isAlmostHom (a := fun i => (a i).map Prod.snd) h)]
    congr; funext i p; simp [act_snd, leftAct]

end FontaineMazurTheory.Local.Lattice
