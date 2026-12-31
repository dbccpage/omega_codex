import Gln.Reciprocity.FontaineMazur.Extension.BaseChange.Filtration
import Gln.Reciprocity.FontaineMazur.Cover.Defs
import Gln.Reciprocity.FontaineMazur.Cover.Marks
import Gln.Reciprocity.FontaineMazur.BaseCurve.Limit

noncomputable section

open Set MetricLattice

namespace FontaineMazurTheory

open Cover

variable {Λ Λ' : DepthSpace} {φ : DepthHom Λ Λ'} {E : Bundle Λ} {F : Bundle Λ'} {P : PrimeDepths Λ}
  {K : Type} [Group K] [SheetGroup K] {law : FrobeniusLaw K} {V : Places P law} {Q : Form K} {d : ℝ}

theorem IsBaseCurve.baseChange {S : (ℝ → ℝ) → E.Sub} (h : IsBaseCurve P S) (b : BaseChange φ E F) :
    IsBaseCurve (P.map φ) fun D => b.sub (S D) where
  isNeutral := have := h.isNeutral; b.isNeutral
  val_eq hD := by rw [b.val_sub, b.dim_eq, h.val_eq hD]
  map_sup hD hD' := by rw [h.map_sup hD hD', InfHomClass.map_inf]
  fermat := by simpa only [PrimeDepths.map_toFun, b.red_smul_sub, b.lat_le_lat] using @h.fermat
  unramified := by simpa only [PrimeDepths.map_toFun, b.contact_smul_sub] using @h.unramified
  rough := by simpa only [b.dim_eq, b.degGE_sub_iff] using h.rough

theorem Cover.IsPrecurve.baseChange {S : (Pt K → ℝ) → E.Sub} (h : IsPrecurve V d S) (b : BaseChange φ E F) :
    IsPrecurve (V.map φ) d fun D => b.sub (S D) where
  pos := h.pos
  dim_eq := b.dim_eq.trans h.dim_eq
  isBaseCurve := h.isBaseCurve.baseChange b
  map_sup hD hD' := by rw [h.map_sup hD hD', InfHomClass.map_inf]
  val_sub_le := by simpa only [b.val_sub] using @h.val_sub_le
  fermat := by simpa only [Places.map_above, b.red_smul_sub, b.lat_le_lat] using @h.fermat

theorem Cover.IsCurve.baseChange {S : (Pt K → ℝ) → E.Sub} (h : IsCurve V Q d S) (b : BaseChange φ E F) :
    IsCurve (V.map φ) Q d fun D => b.sub (S D) where
  toIsPrecurve := h.toIsPrecurve.baseChange b
  deg_eq {D} hD adm := by
    have := h.slopesLE (a := 0) (D := 0) hD ⟨⟨⟨0, contDiff_const, fun _ => rfl⟩, .zero⟩, le_rfl⟩
      (by simpa using adm) (by simp)
    rw [b.deg_sub this.finDeg_right, h.deg_eq hD adm]
  slopesLE := by simpa only [b.slopesLE_iff] using @h.slopesLE

theorem Cover.IsMarks.baseChange {s : Set ℝ} {r ε H : ℝ} {N : Net K r} {n : ℕ} {M : ℝ → K → E.Sub}
    (h : IsMarks V s N ε n H M) (b : BaseChange φ E F) : IsMarks (V.map φ) s N ε n H fun u κ => b.sub (M u κ) :=
  have sup (t : Finset K) (u) : (t.sup fun κ => b.sub (M u κ)) = b.sub (t.sup (M u)) := (map_finset_sup ..).symm
  { one_le := h.one_le
    val_le := by simpa only [b.val_sub] using h.val_le
    span := by simpa only [sup, b.val_sub] using h.span
    degGE := by simpa only [b.degGE_sub_iff] using h.degGE
    dist_le := by simpa only [b.dist_sub] using h.dist_le
    frobenius := by simpa only [sup, Places.map_above, b.lengthMod_smul_sub] using h.frobenius
    separated p good le u hu δ pos Y hY := by
      have ne : N.points.Nonempty := ⟨_, N.round_mem 1⟩
      refine le_trans ?_ (h.separated p good le u hu δ pos
        (N.points.sup' ne fun κ => (M u κ).red (δ • P p))
        fun _ => Finset.le_sup' fun κ => (M u κ).red (δ • P p))
      rw [← b.relVal_lat, b.lat_o, map_finset_sup']
      exact relVal_mono le_rfl (Finset.sup'_le _ _ fun κ hκ => (b.red_smul_sub ..).ge.trans (hY κ hκ)) }

namespace Ground

variable {G : Ground Λ} {G' : Ground Λ'}

theorem HasBaseCurve.extension (h : G.HasBaseCurve P) (e : G.Extension G' φ) : G'.HasBaseCurve (P.map φ) :=
  have ⟨_, h⟩ := h
  ⟨_, h.baseChange e.toBaseChange⟩

theorem HasCurve.extension (h : G.HasCurve V Q) (e : G.Extension G' φ) : G'.HasCurve (V.map φ) Q :=
  have ⟨_, h⟩ := h
  ⟨_, h.baseChange e.toBaseChange⟩

theorem HasMarks.extension {s : Set ℝ} (h : G.HasMarks V s) (e : G.Extension G' φ) : G'.HasMarks (V.map φ) s :=
  fun r hr => (h r hr).imp fun _ h ε hε n => (h ε hε n).imp fun _ ⟨_, h⟩ => ⟨_, h.baseChange e.toBaseChange⟩

end Ground

end FontaineMazurTheory
