import Gln.GaussianModel.Foundations.Cube.RankSpaces.DefinableLattices
import Gln.GaussianModel.Foundations.Ultralimits.Quotient
import Gln.GaussianModel.Ramanujan.HardFields.Witness.Duality

noncomputable section

namespace RamanujanBound.HardFields.Witness

open GaussianFoundations GaussianFoundations.Cube.Space GaussianFoundations.Cube.Space.Order GaussianFoundations.Cost

variable (A : Type) [Ring A] {ι κ : Type}

def whole : Cube.Space.Order A := ⟨⊤, .center A, fun _ _ => trivial, fun _ h x => (Submonoid.mem_center_iff.1 h x).symm⟩

theorem thick (X : AddSubgroup (ι → Univ A)) : (whole A).Thick X := ⟨0, Submonoid.mem_center_iff.2 (by simp), by simp⟩

theorem mem_whole_span [Fintype κ] {m : Matrix ι κ A} {y} : y ∈ (whole A).span m ↔ ∃ x, act m x = y := by
  have (x : Univ A) : x ∈ (whole A).unit := fun N => (N.2.mkQ_surjective (x N)).imp fun _ h => ⟨fun _ => trivial, h⟩
  simp [mem_span, this]

theorem app_eq_act [Fintype ι] (f : Mat ι κ) : f.app = act (V := Univ A) (.of fun k i => (f.row k i : A)) := by
  ext1 x; ext1 k
  simp [Mat.app, act_apply, Finsupp.linearCombination_apply, Finsupp.sum_fintype, Int.cast_smul_eq_zsmul]

theorem isLat_top [Fintype ι] : (whole A).IsLat (⊤ : AddSubgroup (ι → Univ A)) := by
  classical
  convert IsLat.span (f := (1 : Matrix ι ι A)) (thick A _)
  ext; simp [mem_whole_span]

abbrev generic : Lin where
  M := Univ A
  IsSub := (whole A).IsLat
  top {ι} _ := have := Fintype.ofFinite ι; isLat_top A
  inf {ι} _ _ _ := have := Fintype.ofFinite ι; .inf
  map {ι κ} _ _ f _ h := by
    have := Fintype.ofFinite ι; have := Fintype.ofFinite κ
    rw [app_eq_act]; exact ⟨h.df.map fun _ _ => trivial, thick A _⟩
  comap {ι κ} _ _ f _ h := by
    have := Fintype.ofFinite ι; have := Fintype.ofFinite κ
    rw [app_eq_act, ← top_inf_eq (AddSubgroup.comap ..)]; exact (isLat_top A).pull h ⟨1, one_mem _, fun _ _ => trivial⟩

variable {A}

def image [Fintype ι] [Fintype κ] (m : Matrix ι κ A) : (generic A).Sub ι := ⟨(whole A).span m, .span (thick A _)⟩

theorem mem_image [Fintype ι] [Fintype κ] {m : Matrix ι κ A} {y} : y ∈ image m ↔ ∃ x, act m x = y := mem_whole_span A

theorem IsRankFun.exists_space {r : MatFun A} (h : IsRankFun r) {x : Matrix Unit Unit A} (pos : 0 < r x) :
    ∃ (L : Lin) (_ : Ranked L) (φ : Hom (generic A) L), ∃ c > 0,
      ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (m : Matrix ι κ A), rk (φ (image m)) = r m / c := by
  let v : Cube.Space.Measure (whole A) :=
    { fn := r
      right m a _ _ _ := h.right m a
      perm {ι _ _} _ _ _ m e _ _ := by
        classical
        convert h.left ((1 : Matrix ι ι A).submatrix e id) m; ext; simp [Matrix.mul_apply, Matrix.one_apply]
      shear {ι μ _} _ _ _ m n b _ _ := by
        classical
        simpa [Matrix.fromBlocks_mul_fromRows] using h.left (.fromBlocks (1 : Matrix ι ι A) b 0 (1 : Matrix μ μ A)) (.fromRows m n)
      tri a x b _ _ _ := h.add a b ▸ h.tri a x b
      add a b _ _ := h.add a b }
  have c : 0 < v.vol (⊤ : AddSubgroup (Unit → Univ A)) :=
    pos.trans_le ((v.vol_span (m := x) (thick A _)).ge.trans (v.vol_mono (image x).isSub (isLat_top A) le_top))
  have vol {ι : Type} [Fintype ι] (X : AddSubgroup (ι → Univ A)) : (letI := Fintype.ofFinite ι; v.vol X) = v.vol X := by congr!
  have ex {ι κ : Type} [Fintype ι] [Fintype κ] (f : Mat ι κ) (X : (generic A).Sub ι) :
      v.vol (X ⊓ .ker f).group + v.vol (X.map f).group = v.vol X.group := by
    have b := (⊥ : (generic A).Sub κ).isSub
    have z : v.vol (⊥ : AddSubgroup (κ → Univ A)) = 0 := by
      rw [show ⊥ = (whole A).span (0 : Matrix κ κ A) by ext; simp [mem_whole_span, eq_comm], v.vol_span (thick A _)]
      have z {α β : Type} [Fintype α] [Fintype β] : r (0 : Matrix β β A) ≤ r (0 : Matrix α α A) := by
        simpa using (h.left (0 : Matrix β α A) _).trans (h.right (0 : Matrix α α A) (0 : Matrix α β A))
      have := h.add (0 : Matrix κ κ A) (0 : Matrix κ κ A)
      rw [Matrix.fromBlocks_zero, z.antisymm (z (β := κ))] at this
      change r _ = 0; linarith
    have := v.vol_exact X.isSub (Y := ⊥) b (.of fun k i => (f.row k i : A)) (thick A _)
    rwa [← app_eq_act, z, add_zero, sup_bot_eq, add_comm] at this
  let R : Prerank (generic A) :=
    { rank {ι} _ X := letI := Fintype.ofFinite ι; v.vol X.group / v.vol (⊤ : AddSubgroup (Unit → Univ A))
      top := by rw [vol]; exact div_self c.ne'
      exact {ι κ} _ _ f X := by let := Fintype.ofFinite ι; let := Fintype.ofFinite κ; rw [← add_div, ex]
      mono {ι} _ X Y l := by let := Fintype.ofFinite ι; exact div_le_div_of_nonneg_right (v.vol_mono X.isSub Y.isSub l) c.le }
  exact ⟨R.Quot, inferInstance, R.proj, _, c, fun m => (R.rk_proj _).trans (congrArg (· / _) ((vol _).trans (v.vol_span (thick A _))))⟩

end RamanujanBound.HardFields.Witness
