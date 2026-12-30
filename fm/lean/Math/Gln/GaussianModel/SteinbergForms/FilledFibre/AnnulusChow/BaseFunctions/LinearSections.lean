import Gln.GaussianModel.SteinbergForms.Crossing.Fibres.AnnulusSubspaces

noncomputable section
namespace SteinbergForms.Crossing.Fibres
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology Lin.Sub SteinbergRankThree SteinbergRankThree.Bop SteinbergForms.Filling Divisor
variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {ι κ : Type} [Fintype ι] [Fintype κ] {K : Fin 2 → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)]
  {Y : ∀ i, Fibre n (K i)} {𝒜 : Annulus Y} {V W : ∀ i, (K i).Sub ι}

theorem Shares.range {b : Matrix ι κ 𝒜.B} (h : ∀ u v, b u v ∈ 𝒜.sec 0) : Shares 𝒜 fun i y => (valueAt 𝒜 b i y).range := by
  replace h (u v) : b u v ∈ 𝒜.sec (std n fun _ => 0) := (_root_.map_zero (std n)).symm ▸ h u v
  have int (i u v) := And.intro (𝒜.res_mem i (primitive_standard _) (h u v)) (𝒜.off_res i (b u v))
  refine ⟨κ, ‹_›, fun η p => ?_⟩
  have near (i) : ((Y i).gauss.mean fun y => dist (valueAt 𝒜 b i y).range (valueAt 𝒜 b i y).range) < η := by simpa
  exact ⟨0, fun i => ⟨κ, ‹_›, b.map (𝒜.res i), int i, near i⟩, fun _ => b, (eventually_all.2 fun i => tight (c := b.map (𝒜.res i)) (int i) (near i)).mono fun _ => .intro h⟩

variable (𝒜) in
theorem exists_mat (f : Mat ι κ) : ∃ b : Matrix κ ι 𝒜.B, (∀ u v, b u v ∈ 𝒜.sec 0) ∧ ∀ i, ∀ᶠ y in (Y i).gauss.mean.ae, valueAt 𝒜 b i y = .ofMat f := by
  refine ⟨.of fun u v => (f.row u v : ℤ), fun u v => by simpa using zsmul_mem 𝒜.one_mem (f.row u v), fun i => (Y i).gauss.full_le ?_⟩
  have k (z : ℤ) : 𝒜.res i z =ᶠ[(Y i).large] fun _ => z := Germ.coe_eq.1 (map_intCast (𝒜.germ i) z)
  filter_upwards [eventually_all.2 fun u => eventually_all.2 fun v => k (f.row u v)] with y e
  ext; simp only [valueAt, toMap_apply, Matrix.map_apply, Matrix.of_apply, e]
  simp [Mat.app, Finsupp.linearCombination_apply, Finsupp.sum_fintype, ← zsmul_one, -zsmul_eq_mul]

theorem Shares.mapMat (h : Shares 𝒜 fun i _ => V i) (f : Mat ι κ) : Shares 𝒜 fun i _ => (V i).map f :=
  let ⟨_, m, e⟩ := exists_mat 𝒜 f; (h.image m).congr fun i => (e i).mono fun _ e => by simp [e]

theorem Shares.mat (f : Mat ι κ) : Shares 𝒜 fun i _ => (⊤ : (K i).Sub ι).map f :=
  let ⟨_, m, e⟩ := exists_mat 𝒜 f; (Shares.range m).congr fun i => (e i).mono fun _ e => by simp [e, Lin.Map.range]

variable (𝒜 V) in
def Sliced : Prop := ∃ (κ : Type) (_ : Fintype κ) (f : Mat ι κ) (R : ∀ i, (K i).Sub κ), (Shares 𝒜 fun i _ => R i) ∧ ∀ i, (R i).comap f = V i

section
variable {K K' : Lin} [Tensor K] [Tensor K']

def kerOf (A : κ → ι → K.Sub (Unit ⊕ Unit)) : K.Sub ι :=
  ((Finset.univ.inf fun p : κ × ι => (A p.1 p.2).comap (.pull (Sum.elim (fun _ => Sum.inl p.2) fun _ => Sum.inr p))) ⊓
    (⊥ : K.Sub κ).comap (∑ v, .pull fun u => Sum.inr (u, v))).map .fst

omit [SteinbergRankThree.Datum] in
theorem map_kerOf (φ : SitedFieldEmbedding K K') (A : κ → ι → K.Sub (Unit ⊕ Unit)) : φ (kerOf A) = kerOf (φ <| A · ·) := by simp [kerOf]

theorem ker_toMap [ValuedField K] (A : Matrix κ ι (Bop K)) : (toMap A).ker = kerOf fun u v => (val (A u v)).graph := by
  have g (a : Bop K) (z) : z ∈ (val a).graph ↔ val a (fun _ => z (.inl ())) () = z (.inr ()) := by
    rw [← Sum.elim_comp_inl_inr z]; exact (show (val a).graph.Rel (z ∘ .inl) (z ∘ .inr) ↔ _ by simp [funext_iff, Function.comp_def, Unique.forall_iff])
  symm; ext x; simp only [kerOf, Lin.Sub.mem_map]
  refine ⟨fun ⟨y, k, e⟩ => ?_, fun k => ⟨Sum.elim x fun p => val (A p.1 p.2) (fun _ => x p.2) (), ?_⟩⟩
  · simp [g, funext_iff, toMap_apply] at k e ⊢; simpa [← e, k.1] using k.2
  · simpa [g, funext_iff, toMap_apply] using k

end

theorem Shares.graph {a : ∀ i, Bop (K i)} {e : ∀ i, Fin 2 → Fin 2 → Bop (K i)} (h : Shares 𝒜 fun i _ => (val (e i 0 0 + a i * e i 1 0)).range)
    (mul : ∀ i u v x y, e i u v * e i x y = if v = x then e i u y else 0) (sum : ∀ i, e i 0 0 + e i 1 1 = 1) (com : ∀ i u v, Commute (e i u v) (a i))
    (const : ∀ u v, ∃ b ∈ 𝒜.sec 0, ∀ i, 𝒜.res i b =ᶠ[(Y i).large] fun _ => e i u v) : Shares 𝒜 fun i _ => (val (a i)).graph := by
  choose b m k using const
  have H (j) := h.image (b := .of fun (u : Unit ⊕ Unit) _ => b j (u.elim 0 1)) fun _ _ => m ..
  refine ((H 0).sup (H 1)).congr fun i => (Y i).gauss.full_le ?_
  filter_upwards [eventually_all.2 fun u => eventually_all.2 (k u · i)] with y k
  have E (j x) : valueAt 𝒜 (.of fun (u : Unit ⊕ Unit) (_ : Unit) => b j (u.elim 0 1)) i y (val (e i 0 0 + a i * e i 1 0) x) =
      Sum.elim (val (e i j 0) x) (val (a i) (val (e i j 0) x)) := by
    have p : e i j 0 * (e i 0 0 + a i * e i 1 0) = e i j 0 := by simp [mul_add, (com ..).left_comm, mul]
    have q : e i j 1 * (e i 0 0 + a i * e i 1 0) = a i * e i j 0 := by simp [mul_add, (com ..).left_comm, mul]
    ext (_ | _) <;> simp only [valueAt, toMap_apply, Fintype.sum_unique, Matrix.map_apply, Matrix.of_apply, k]
    exacts [congr(val $p x ()), congr(val $q x ())]
  have g (x) : Sum.elim x (val (a i) x) ∈ (val (a i)).graph := show (val (a i)).graph.Rel x _ by simp
  refine le_antisymm (sup_le ?_ ?_) fun z m => ?_
  iterate 2
    intro _ p; obtain ⟨_, q, rfl⟩ := Lin.Map.mem_image.1 p; obtain ⟨x, -, rfl⟩ := Lin.Map.mem_image.1 q
    rw [E]; exact g _
  rw [← Sum.elim_comp_inl_inr z] at m ⊢; generalize z ∘ .inl = x, z ∘ .inr = y at m
  obtain rfl : val (a i) x = y := by simpa using show (val (a i)).graph.Rel x y from m
  have M {f : (K i).Map Unit (Unit ⊕ Unit)} {g : (K i).Map Unit Unit} (x) : f (g x) ∈ f.image g.range := Lin.Map.mem_image.2 ⟨_, by simp, rfl⟩
  refine Lin.Sub.mem_sup.2 ⟨_, M (val (e i 0 0) x), _, M (val (e i 0 1) x), ?_⟩
  have : val (e i 0 0) (val (e i 0 0) x) + val (e i 1 0) (val (e i 0 1) x) = x := by
    simpa using congr(val $(show e i 0 0 * e i 0 0 + e i 1 0 * e i 0 1 = 1 by simp [mul, sum]) x)
  rw [E, E, ← Sum.elim_add_add, ← _root_.map_add, this]

namespace Sliced

theorem of_shares (h : Shares 𝒜 fun i _ => V i) : Sliced 𝒜 V := ⟨ι, ‹_›, 1, V, h, by simp⟩
theorem congr : Sliced 𝒜 V → (∀ i, V i = W i) → Sliced 𝒜 W := fun h e => funext e ▸ h

theorem comap (h : Sliced 𝒜 V) (g : Mat κ ι) : Sliced 𝒜 fun i => (V i).comap g :=
  let ⟨_, _, f, R, h, e⟩ := h; ⟨_, ‹_›, f.comp g, R, h, fun i => by ext; simp [← e]⟩

theorem top : Sliced 𝒜 fun i => (⊤ : (K i).Sub ι) := ((of_shares (ι := Unit) .bot).comap 0).congr fun _ => by ext; simp

theorem inf : Sliced 𝒜 V → Sliced 𝒜 W → Sliced 𝒜 fun i => V i ⊓ W i
  | ⟨_, _, f, R, h, a⟩, ⟨_, _, g, S, k, b⟩ => ⟨_, inferInstance, f.pair g, fun i => (R i).prod (S i),
    ((h.mapMat .inl).sup (k.mapMat .inr)).congr fun _ => .of_forall fun _ => (prod_eq_sup ..).symm, fun i => by ext; simp [← a, ← b]⟩

theorem map (h : Sliced 𝒜 V) (g : Mat ι κ) : Sliced 𝒜 fun i => (V i).map g := by
  obtain ⟨ν, _, f, R, h, e⟩ := h
  have := (h.mapMat (Mat.pair (-1 : Mat ν ν) (0 : Mat ν κ))).sup (Shares.mat (𝒜 := 𝒜) (f.pair g))
  refine ⟨ν ⊕ κ, inferInstance, .pair 0 1, fun i => (R i).map (.pair (-1) 0) ⊔ (⊤ : (K i).Sub ι).map (f.pair g), this, fun i => ?_⟩
  ext x; simp only [← e, Lin.Sub.mem_comap, Lin.Sub.mem_sup, Lin.Sub.mem_map]
  constructor
  · rintro ⟨-, ⟨r, m, rfl⟩, -, ⟨y, -, rfl⟩, k⟩
    obtain ⟨rfl, rfl⟩ : r = f.app y ∧ g.app y = x := by simpa [funext_iff, neg_add_eq_zero] using k
    exact ⟨y, m, rfl⟩
  · rintro ⟨y, m, rfl⟩; exact ⟨_, ⟨_, m, rfl⟩, _, ⟨y, Lin.Sub.mem_top, rfl⟩, by simp [funext_iff]⟩

theorem finsetInf {J : Type} (s : Finset J) {V : J → ∀ i, (K i).Sub ι} (h : ∀ j, Sliced 𝒜 (V j)) : Sliced 𝒜 fun i => s.inf (V · i) := by
  induction s using Finset.cons_induction with
  | empty => exact top
  | cons j s _ k => simpa using (h j).inf k

theorem kerOf {A : ∀ i, κ → ι → (K i).Sub (Unit ⊕ Unit)} (h : ∀ u v, Sliced 𝒜 (A · u v)) : Sliced 𝒜 fun i => kerOf (A i) :=
  ((finsetInf .univ fun p : κ × ι => (h p.1 p.2).comap _).inf ((of_shares .bot).comap _)).map _

end Sliced
end SteinbergForms.Crossing.Fibres
