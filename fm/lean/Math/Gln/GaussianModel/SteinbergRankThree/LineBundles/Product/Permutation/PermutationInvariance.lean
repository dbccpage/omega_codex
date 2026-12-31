import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.Permutation.Defs
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.Length.BoundedLattices

noncomputable section
namespace SteinbergRankThree.Bundles
open GaussianFoundations Maass RankTwoForms ValuedField Lam MulOpposite Function

variable {K : Lin} [Tensor K] [ValuedField K] {g : Equiv.Perm Site} {ι : Type}

theorem column_perm [Finite ι] (g : Equiv.Perm Site) (v : ι → Bop K) : column (g • v) = (perm g).onMap (column v) := by simp [column]

section
variable [Datum] {M M' : Type*} [AddCommGroup M] [Module (UnitBallSubring₆ K) M] [AddCommGroup M'] [Module (UnitBallSubring₆ K) M']

theorem perm_mem_cols [Fintype ι] {v : ι → Bop K} {Z} (g : Equiv.Perm Site) (m : v ∈ cols Z) : g • v ∈ cols (move g Z) := by
  rw [mem_cols, column_perm]; simpa only [move_act, move_ball] using (move_le_move_iff (g := g)).2 m

theorem length_le_of_rel (g) {A : Submodule (UnitBallSubring₆ K) M} {B : Submodule (UnitBallSubring₆ K) M'}
    (h : ∀ (n : ℕ) (y : Fin n → M'), (∀ i, y i ∈ B) → ∃ x : Fin n → M, (∀ i, x i ∈ A) ∧
      ∀ c : Fin n → UnitBallSubring₆ K, ∑ i, c i • x i = 0 → ∑ i, UnitBallSubring₆.perm K g (c i) • y i = 0) : length B ≤ length A := by
  unfold length
  refine iSup_le fun n => iSup₂_le fun π l => ?_
  obtain ⟨x, m, h⟩ := h n (fun i => π fun j => if i = j then 1 else 0) fun _ => l ⟨_, rfl⟩
  refine le_iSup_of_le n (le_iSup₂_of_le (Fintype.linearCombination _ x) (by rintro _ ⟨c, rfl⟩; rw [Fintype.linearCombination_apply]; exact sum_mem fun i _ => A.smul_mem _ (m i)) ?_)
  refine le_iInf fun ⟨Z, b, k⟩ => iInf_le_of_le ⟨move g Z, by simpa using b.move g, fun v o => ?_⟩ ?_
  · obtain ⟨c, z, e⟩ := k (move_inv_move g Z ▸ perm_mem_cols g⁻¹ o)
    exact ⟨fun i => UnitBallSubring₆.perm K g (c i), (π.pi_apply_eq_sum_univ _).trans (h c z), (congrArg (g • ·) e).trans (smul_inv_smul ..)⟩
  · conv_lhs => arg 1; rw [← move_ball g]
    unfold extendedLength; rw [move_within_iff, len_move]

theorem length_semilinear_le (f : M →ₛₗ[UnitBallSubring₆.perm K g] M') (A) : length (Submodule.map f A) ≤ length A := length_le_of_rel g fun n y m => by
  choose x m e using m
  exact ⟨x, m, fun c z => by simpa only [map_sum, map_smulₛₗ, e, map_zero] using congrArg f z⟩

theorem length_semilinear {f : M →ₛₗ[UnitBallSubring₆.perm K g] M'} {A : Submodule (UnitBallSubring₆ K) M} (h : ∀ x ∈ A, f x = 0 → x = 0) : length (A.map f) = length A :=
  (length_semilinear_le f A).antisymm <| length_le_of_rel g⁻¹ fun n y m => ⟨fun i => f (y i), fun i => ⟨_, m i, rfl⟩, fun c z =>
    h _ (sum_mem fun i _ => A.smul_mem _ (m i)) <| by
      have e (a) : UnitBallSubring₆.perm K g (UnitBallSubring₆.perm K g⁻¹ a) = a := Subtype.ext (congrArg op (smul_inv_smul g _))
      simpa only [map_sum, map_smulₛₗ, e] using z⟩

theorem relLength_semilinear (f : M →ₛₗ[UnitBallSubring₆.perm K g] M') (A B) : relLength (Submodule.map f A) B = relLength A (B.comap f) := by
  refine .trans (congrArg length ?_) (length_semilinear (f := (B.comap f).mapQ B f le_rfl) ?_)
  · exact SetLike.coe_injective ((Set.image_image ..).trans (Set.image_image ((B.comap f).mapQ B f le_rfl) (B.comap f).mkQ _).symm)
  · rintro _ ⟨x, -, rfl⟩; simp

end

namespace SiteEquiv
variable {M M' : Type*} [AddCommGroup M] [Module (Bop K)ᵐᵒᵖ M] [AddCommGroup M'] [Module (Bop K)ᵐᵒᵖ M'] (e : SiteEquiv K M M' g) {x : M}

@[simp] theorem conj_apply (Φ x) : e.conj Φ (e x) = e (Φ x) := congrArg (fun x => e (Φ x)) (e.symm_apply x)

theorem conj_eq {Φ Ψ} : e.conj Φ = Ψ ↔ ∀ x, e (Φ x) = Ψ (e x) := by simp only [LinearMap.ext_iff, e.surjective.forall, conj_apply]

@[simp] theorem mem_sub {A} : e x ∈ e.sub A ↔ x ∈ A := (congrArg (· ∈ A) (e.symm_apply x)).to_iff

theorem sub_eq {A B} : e.sub A = B ↔ ∀ x, e x ∈ B ↔ x ∈ A := by rw [eq_comm]; simp only [SetLike.ext_iff, e.surjective.forall, mem_sub]

@[simp] theorem symm_sub (A) : e.symm.sub (e.sub A) = A := e.sub.symm_apply_apply A

theorem sub_comap (Φ A) : e.sub (.comap Φ A) = (e.sub A).comap (e.conj Φ) := e.sub_eq.2 (by simp)

theorem sub_ker (Φ) : e.sub (LinearMap.ker Φ) = LinearMap.ker (e.conj Φ) := e.sub_eq.2 (by simp)

theorem sub_map (Φ A) : e.sub (.map Φ A) = (e.sub A).map (e.conj Φ) := e.sub_eq.2 (by simp [e.surjective.exists])

theorem sub_range (Φ) : e.sub (LinearMap.range Φ) = LinearMap.range (e.conj Φ) := by simpa using e.sub_map Φ ⊤

theorem le_dim_sub (A) : dim A ≤ dim (e.sub A) := dim_le_iff.2 fun n x m => by
  refine le_trans (ENNReal.ofReal_le_ofReal (sub_le_sub_left ?_ _)) (le_dim (x := fun i => e (x i)) (by simpa))
  refine (rk_mono (colSpan_le_iff.2 fun v k => ?_)).trans_eq ((perm g).rk_eq _)
  obtain ⟨v, rfl⟩ := MulAction.surjective g v
  have k : v ∈ LinearMap.ker (combine K x) := e.injective (by simpa using k)
  exact le_of_eq_of_le (by simp [column_perm, Lin.Map.range]) ((perm g).mono (le_colSpan k))

@[simp] theorem dim_sub (A) : dim (e.sub A) = dim A := le_antisymm (by simpa using e.symm.le_dim_sub (e.sub A)) (e.le_dim_sub A)

@[simp] theorem realDim_perm_sub (A) : realModuleDim₂ (e.sub A) = realModuleDim₂ A := congrArg ENNReal.toReal (e.dim_sub A)

variable [Datum] (A B : Submodule (UnitBallSubring₆ K) M) (Φ : Module.End (Bop K)ᵐᵒᵖ M)

@[simp] theorem mem_lat {A} : e x ∈ e.lat A ↔ x ∈ A := (congrArg (· ∈ A) (e.symm_apply x)).to_iff

theorem lat_eq {A B} : e.lat A = B ↔ ∀ x, e x ∈ B ↔ x ∈ A := by rw [eq_comm]; simp only [SetLike.ext_iff, e.surjective.forall, mem_lat]

@[simp] theorem symm_lat : e.symm.lat (e.lat A) = A := e.lat.symm_apply_apply A

theorem lat_restrictScalars (A : Submodule (Bop K)ᵐᵒᵖ M) : e.lat (A.restrictScalars _) = (e.sub A).restrictScalars _ := rfl

theorem lat_comap : e.lat (A.comap (Φ.restrictScalars _)) = (e.lat A).comap ((e.conj Φ).restrictScalars _) := e.lat_eq.2 (by simp)

theorem lat_ker : e.lat (LinearMap.ker (Φ.restrictScalars (UnitBallSubring₆ K))) = LinearMap.ker ((e.conj Φ).restrictScalars (UnitBallSubring₆ K)) := e.lat_eq.2 (by simp)

theorem lat_map : e.lat (A.map (Φ.restrictScalars _)) = (e.lat A).map ((e.conj Φ).restrictScalars _) := e.lat_eq.2 (by simp [e.surjective.exists])

theorem lat_pi {ι : Type*} (A : ι → Submodule (UnitBallSubring₆ K) M) : (e.pi ι).lat (.pi .univ A) = .pi .univ fun i => e.lat (A i) := (lat_eq _).2 (by simp)

def semilinear : M →ₛₗ[UnitBallSubring₆.perm K g] M' := ⟨⟨e, map_add e⟩, fun a => e.map_smul a.1⟩

@[simp] theorem semilinear_apply (x) : e.semilinear x = e x := rfl

theorem lat_eq_map : e.lat A = A.map e.semilinear := e.lat_eq.2 (by simp)

theorem lat_span (S) : e.lat (.span _ S) = .span _ (e '' S) := (e.lat_eq_map _).trans (Submodule.map_span ..)

theorem lat_deep (t) : e.lat (deep t A) = deep t (e.lat A) := e.lat_eq.2 fun x => by
  have k (x) : mulPower K M' t (e x) = e (mulPower K M t x) := by simp [mulPower, (Bop.on_power (K := K) ∅ t).fixed (g := g)]
  simp [deep, e.surjective.exists, k]

theorem perm_lat_latticeInterior : e.lat (opn A) = opn (e.lat A) := by simp only [opn, OrderIso.map_iSup, lat_deep]

theorem lat_openLat (v : ι → M) : e.lat (openLat K v) = openLat K fun i => e (v i) := by rw [openLat, perm_lat_latticeInterior, lat_span, ← Set.range_comp]; rfl

theorem isLat {A} : IsLat A → IsLat (e.lat A) := fun ⟨B, f, h⟩ => ⟨e.lat B, e.lat_eq_map B ▸ f.map _, by rw [← perm_lat_latticeInterior, h]⟩

@[simp] theorem shallow_lat : Shallow (e.lat A) (e.lat B) ↔ Shallow A B := by simp only [Shallow, ← lat_deep, OrderIso.le_iff_le]

@[simp] theorem length_lat : length (e.lat A) = length A := e.lat_eq_map A ▸ length_semilinear (by simp)

@[simp] theorem relLength_lat : relLength (e.lat A) (e.lat B) = relLength A B := by
  rw [e.lat_eq_map A, relLength_semilinear]; exact congrArg _ (SetLike.ext fun _ => e.mem_lat)

@[simp] theorem realRelLength_perm_lat : rlen (e.lat A) (e.lat B) = rlen A B := congrArg ENNReal.toReal (e.relLength_lat A B)

end SiteEquiv

end SteinbergRankThree.Bundles
