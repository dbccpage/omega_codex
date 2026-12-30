import Gln.Reciprocity.FontaineMazur.Ground.Pairing.Embedding
import Gln.Reciprocity.FontaineMazur.Ground.Pairing.AbstractPairings
import Gln.Reciprocity.FontaineMazur.Ground.Product.DisjointFactors
import Gln.Reciprocity.FontaineMazur.Ground.Lattice.Degree

noncomputable section

open Set Filter Topology MeasureTheory MetricLattice RealFiltration
open scoped NNReal ENNReal CatZeroCone RealInnerProductSpace

namespace FontaineMazurTheory.Pairing.Sum

open Bundle

variable {Λ : DepthSpace} {E F P : Bundle Λ} {δ η : Λ} {R R' : ℝ} {x : RealFiltration E.Sub}

theorem bounded_induction {p : RealFiltration E.Sub → Prop} (closed : IsClosed {x | p x})
    (bounded : ∀ x R, RealFiltration.IsBounded x R → p x) (x) : p x :=
  closed.mem_of_tendsto x.tendsto_truncate (.of_forall fun R => bounded _ _ (x.isBounded_truncate R))

theorem finite_induction {p : RealFiltration E.Sub → Prop} (closed : IsClosed {x | p x})
    (finite : ∀ x : RealFiltration E.Sub, x.IsFinite → (∀ a, (x.step a).FinDeg) → p x) (x) : p x :=
  (dense_isFinite_and_stepsIn (K := ⟨{S : E.Sub | S.FinDeg}, fun _ h _ k => h.sup k, fun _ h _ k => h.inf k⟩)
    E.dense_finDeg Sub.FinDeg.top Sub.FinDeg.bot).induction (fun x h => finite x h.1 h.2.1) closed x

theorem eventually_neg_vadd_le (Y Z : E.Lat) : ∀ᶠ η : Λ in atTop, -η +ᵥ Y ≤ Z := by
  obtain ⟨δ, -, h⟩ := Y.exists_le_vadd Z
  exact (eventually_ge_atTop δ).mono fun η le => Lat.neg_vadd_le_iff.2 (h.trans (Lat.vadd_le_vadd le le_rfl))

theorem eventually_red_le (hδ : 0 ≤ δ) (hx : x.IsBounded R) (a : ℝ) :
    ∀ᶠ η : Λ in atTop, a • δ +ᵥ (x.step a).red η ≤ filtLat δ x :=
  (eventually_neg_vadd_le (a • δ +ᵥ E.o) (filtLat δ x)).mono fun η h => by
    rw [Sub.red, Sub.vadd_cut, Sub.cut_le_iff, vadd_comm]
    exact ⟨h, (filtLat_le_iff hδ hx).1 le_rfl a⟩

theorem filtLat_mem (hδ : 0 ≤ δ) (hx : x.IsBounded R) {K : Set E.Lat} (closed : IsClosed K) (sup : SupClosed K)
    (h : ∀ a : ℝ, ∀ᶠ η : Λ in atTop, a • δ +ᵥ (x.step a).red η ∈ K) : filtLat δ x ∈ K := by
  choose η hη using fun a => ((h a).and (eventually_red_le hδ hx a)).exists
  obtain ⟨M, mem, lub⟩ := Lat.exists_isLUB_mem_closure (s := K ∩ Iic (filtLat δ x)) ⟨_, hη 0⟩ ⟨_, fun _ h => h.2⟩
    (SupClosed.directedOn fun _ h _ k => ⟨sup h.1 k.1, sup_le h.2 k.2⟩)
  rw [(closed.inter isClosed_Iic).closure_eq] at mem
  refine le_antisymm mem.2 ((filtLat_le_iff hδ hx).2 fun a => ?_) ▸ mem.1
  have := lub.1 (hη a)
  rw [Sub.red, Sub.vadd_cut, Sub.cut_le_iff] at this
  exact this.2

section

variable (t : Tensor E F P)

theorem monotone_lat (Z : F.Lat) : Monotone (t.lat · Z) := .of_map_inf fun _ _ => t.inf_lat ..

theorem lat_filtLat_le (hδ : 0 ≤ δ) (hx : x.IsBounded R) {Z : F.Lat} {W : P.Lat}
    (h : ∀ a : ℝ, ∀ᶠ η : Λ in atTop, t.lat (a • δ +ᵥ (x.step a).red η) Z ≤ W) : t.lat (filtLat δ x) Z ≤ W := by
  have mono := monotone_lat t Z
  refine filtLat_mem (K := {Y | t.lat Y Z ≤ W}) hδ hx (isClosed_le ?_ continuous_const) (fun Y h Y' h' => ?_) h
  · exact (lipschitzWith_of_val_sub_le mono (C := F.dim) fun _ _ _ => by simp [mul_sub]).continuous
  · refine (eq_of_le_of_val_le (mono.le_map_sup Y Y') ?_).ge.trans (sup_le h h')
    have := val_sup_add_val_inf (t.lat Y Z) (t.lat Y' Z)
    simp only [← t.inf_lat, t.val_lat] at this ⊢
    linear_combination F.dim * val_sup_add_val_inf Y Y' - this

theorem lat_vol_left (Y : E.Lat) (Z : F.Lat) (S : E.Sub) :
    (t.lat Y Z).vol (t.left S) = F.dim * Y.vol S + val Z * val S := by
  refine E.dense_finDeg.induction (P := fun S => (t.lat Y Z).vol (t.left S) = F.dim * Y.vol S + val Z * val S)
    (fun S hS => ?_) (isClosed_eq (by fun_prop) (by fun_prop)) S
  have h := t.lat_deg_inf Y Z hS .top
  have k := t.lat_deg_inf E.o F.o hS .top
  simp [Lat.deg] at h k
  linarith

theorem lat_red_le (hη : 0 ≤ η) (S : E.Sub) (T : F.Sub) (δ : Λ) :
    t.lat (S.red δ) (T.red η) ≤ (t.left S ⊓ t.right T).red η ⊔ t.lat (-δ +ᵥ E.o) (T.red η) := by
  have e : t.lat E.o (T.red η) = (t.right T).red η := by rw [Sub.red, ← t.cut_right]; simp [Sub.red]
  have zero : contact η (t.left S) (t.right T) = 0 := by
    have := Sub.red_vol hη (t.left S) (t.right T)
    rw [← e, lat_vol_left, Sub.val_red hη, Lat.o_vol] at this
    rw [contact, relVal, t.val_inf, t.val_left]; linarith
  rw [(contact_eq_zero_iff_inf hη).1 zero, Sub.red.eq_1 δ, ← t.cut_left, e, Sub.red.eq_1 η (t.left S),
    Sub.cut_inf _ _ (Sub.le_red ..), Sub.cut_sup]
  exact Sub.cut_mono le_rfl (le_inf (Sub.red_le_o hη _) le_rfl) le_sup_right

theorem lat_le_filtLat {y : RealFiltration F.Sub} (hδ : 0 ≤ δ) (hx : x.IsBounded R) (hy : y.IsBounded R') :
    t.lat (filtLat δ x) (filtLat δ y) ≤ filtLat δ (t.sum x y) := by
  refine lat_filtLat_le t hδ hx fun a => ?_
  filter_upwards [eventually_neg_vadd_le (a • δ +ᵥ t.lat E.o (filtLat δ y)) (filtLat δ (t.sum x y))] with ε low
  refine lat_filtLat_le t.swap hδ hy fun b => ?_
  filter_upwards [eventually_ge_atTop 0, eventually_red_le hδ hy b,
    eventually_red_le hδ (t.isBounded_sum hx hy) (a + b)] with η hη inY inSum
  rw [t.swap_lat, t.vadd_lat, t.lat_vadd]
  grw [lat_red_le t hη, t.inf_le_step_sum, Lat.vadd_sup, Lat.vadd_sup]
  refine sup_le (by rwa [vadd_vadd, ← add_smul]) (le_trans ?_ low)
  rw [← t.lat_vadd (b • δ), t.vadd_lat, vadd_comm, Lat.vadd_le_vadd_iff, Lat.vadd_le_vadd_iff]
  exact monotone_lat t.swap _ inY

end

structure Exact (Y : E.Lat) (S T : E.Sub) : Prop where
  left : S.FinDeg
  right : T.FinDeg
  le : Y.deg (S ⊔ T) + Y.deg (S ⊓ T) ≤ Y.deg S + Y.deg T

variable {Y : E.Lat}

theorem Exact.inf_sup {S S' T T' : E.Sub} (h : Exact Y S T') (k : Exact Y S' T) (hS : S' ≤ S) (hT : T' ≤ T) :
    Exact Y (S ⊓ T) (S' ⊔ T') := by
  have inf := h.left.inf k.right
  have sup := k.left.sup h.right
  have use {A B U V : E.Sub} (hA : A.FinDeg) (hB : B.FinDeg) (e : A ⊔ B = U) (e' : A ⊓ B = V) :
      Y.deg A + Y.deg B ≤ Y.deg U + Y.deg V := e ▸ e' ▸ Y.deg_supermodular hA hB
  have h₁ := use (inf.sup sup) h.left (U := S ⊔ T') (V := S ⊓ T ⊔ S') (by order)
    (by rw [← sup_assoc, sup_inf_assoc_of_le _ (sup_le inf_le_left hS)]; order)
  have h₂ := use (inf.sup k.left) k.right (U := S' ⊔ T) (V := S ⊓ T) (by order) (by order)
  have h₃ := use (inf.inf sup) k.left (U := S ⊓ (S' ⊔ T')) (V := S' ⊓ T)
    (by rw [inf_right_comm, inf_sup_assoc_of_le _ (le_inf hS le_sup_left)]; order) (by order)
  have h₄ := use (h.left.inf sup) h.right (U := S' ⊔ T') (V := S ⊓ T') (by order) (by order)
  exact ⟨inf, sup, by linarith [h.le, k.le]⟩

theorem Exact.sort {x y : RealFiltration E.Sub} (h : ∀ a b, Exact Y (x.step a) (y.step b)) (a b : ℝ) :
    Exact Y ((x ⊓ y).step a) ((x ⊔ y).step b) := by
  rcases le_total a b with le | le
  · exact (h a b).inf_sup (h b a) (x.antitone_step le) (y.antitone_step le)
  · have : (x ⊓ y).step a ≤ (x ⊔ y).step b := ((x ⊓ y).antitone_step le).trans (inf_le_sup (a := x) (b := y) b)
    exact ⟨(h a a).1.inf (h a a).2, (h b b).1.sup (h b b).2, by
      rw [sup_eq_right.2 this, inf_eq_left.2 this, add_comm]⟩

theorem lovasz_vol_coneAdd {x y : RealFiltration E.Sub} (h : ∀ a b, Exact Y (x.step a) (y.step b))
    (k : ∀ a b, Exact E.o (x.step a) (y.step b)) : (x ∔ y).lovasz Y.vol = x.lovasz Y.vol + y.lovasz Y.vol := by
  obtain ⟨C, lip⟩ := Y.exists_lipschitzWith_vol
  obtain ⟨K, pos, near⟩ : ∃ K > 0, ∀ u v : RealFiltration E.Sub, |u.lovasz Y.vol - v.lovasz Y.vol| ≤ K * dist u v :=
    ⟨C * √(CompleteMetricLattice.mass E.Sub) + 1, by positivity, fun u v => by
      grw [abs_lovasz_sub_le u v lip, relVal_add_relVal_le_dist]; linarith [dist_nonneg (x := u) (y := v)]⟩
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨u, v, ⟨-, -, sum, total⟩, lt⟩ := exists_dist_lt_of_sort_shift (x := x) (y := y) (ε := ε / 2 / K)
    (P := fun u v => (∀ a b, Exact Y (u.step a) (v.step b)) ∧ (∀ a b, Exact E.o (u.step a) (v.step b)) ∧
      u ∔ v = x ∔ y ∧ u.lovasz Y.vol + v.lovasz Y.vol = x.lovasz Y.vol + y.lovasz Y.vol) ⟨h, k, rfl, rfl⟩
    (fun s u v ⟨h, k, sum, total⟩ => by
      refine ⟨fun _ _ => Exact.sort h _ _, fun _ _ => Exact.sort k _ _, by rw [sort_shift_coneAdd, sum], ?_⟩
      have : (u ⊔ v).lovasz Y.vol - u.lovasz Y.vol = v.lovasz Y.vol - (u ⊓ v).lovasz Y.vol := by
        rw [lovasz_sub_lovasz _ _ lip, lovasz_sub_lovasz _ _ lip]
        congr 1 with a
        have e := (h a a).le.antisymm (Y.deg_supermodular (h a a).1 (h a a).2)
        have e' := (k a a).le.antisymm (E.o.deg_supermodular (h a a).1 (h a a).2)
        simp only [Lat.deg, Lat.o_vol, step_sup, step_inf] at e e' ⊢
        linarith
      rw [lovasz_translate (integrable_layerCakeIntegrand _ lip), lovasz_translate (integrable_layerCakeIntegrand _ lip)]
      linarith) (by positivity)
  have two : (v ∔ v).lovasz Y.vol = 2 * v.lovasz Y.vol := by
    have := congrArg (lovasz Y.vol) (EuclideanCone.smul_coneAdd_smul 1 1 v)
    rw [RealFiltration.one_smul, lovasz_smul] at this
    rw [this]; norm_num
  have h₁ := abs_le.1 (near u v)
  have h₂ := abs_le.1 ((near _ _).trans (mul_le_mul_of_nonneg_left (EuclideanCone.dist_coneAdd_right_le u v v) pos.le))
  rw [lt_div_iff₀' pos] at lt
  rw [← sum, ← total, Real.dist_eq, abs_le]
  constructor <;> linarith

variable {ι : Type*} [Countable ι] {G : Ground Λ}

theorem split_sum_eq {s : Set ι} {x y : RealFiltration G.Sub} (hx : G.FiltOn s x) (hy : G.FiltOn sᶜ y) :
    (G.split s).sum x y = x ∔ y :=
  congrArg₂ ConeAdd.coneAdd (RealFiltration.ext fun a => (hx a).left) (RealFiltration.ext fun a => (hy a).right)

theorem copySum_rec (G : Ground Λ) (s : Finset ι) (x y : ι → RealFiltration G.Sub)
    (p : Finset ι → RealFiltration G.Sub → RealFiltration G.Sub → Prop) (zero : p ∅ 0 0)
    (step : ∀ i ∈ s, ∀ u (hi : i ∉ u) X Y (t : Tensor G.toBundle G.toBundle G.toBundle),
      p u X Y → p (u.cons i hi) (t.sum (x i) X) (t.sum (y i) Y)) : p s (G.copySum s x) (G.copySum s y) := by
  have none : G.FiltOn ((∅ : Finset ι) : Set ι) 0 := fun a => by rw [step_zero]; split_ifs <;> simp
  refine (EuclideanCone.coneSum_induction_on₂
    (P := fun (u : Finset ι) X Y => G.FiltOn (u : Set ι) X ∧ G.FiltOn (u : Set ι) Y ∧ p u X Y) s ⟨none, none, zero⟩
    fun i mem u hi X Y ⟨hX, hY, h⟩ => ?_).2.2
  have on (z) {Z} (hZ : G.FiltOn (u : Set ι) Z) : G.FiltOn (u.cons i hi : Set ι) ((G.copy i).filt z ∔ Z) :=
    fun a f hf => by
      rw [← Embedding.step_filt, Embedding.filt_coneAdd]
      congr 2 <;> ext b
      exacts [G.on_copy (by simp) _ f hf, (hZ b).mono (by simp) f hf]
  have eq (z) {Z} (hZ : G.FiltOn (u : Set ι) Z) :
      ((G.split {i}).comap (G.copy i) (.refl _)).sum z Z = (G.copy i).filt z ∔ Z := by
    rw [Tensor.comap_sum, Embedding.refl_filt]
    exact split_sum_eq (fun _ => G.on_copy_self _) fun a => (hZ a).mono (by simpa)
  exact ⟨on _ hX, on _ hY, eq _ hX ▸ eq _ hY ▸ step i mem u hi X Y _ h⟩

end FontaineMazurTheory.Pairing.Sum
