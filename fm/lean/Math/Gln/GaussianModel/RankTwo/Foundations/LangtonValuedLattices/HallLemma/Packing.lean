import Gln.GaussianModel.RankTwo.Foundations.TensorProducts.Length
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.IntegralComplements

noncomputable section
namespace RankTwoForms.ValuedField.Hall
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {Y Z : K.Mod ι} {A B : K.Mod (ι × μ)} {G : K.Sub κ}
  {Q : K.Sub Unit} {Φ : K.Sub (μ ⊕ Unit)} {T R : Set Site} {t : ℝ}

def Unimodular (G : K.Sub κ) : Prop := ∀ ⦃μ : Type⦄ [Finite μ] (f : Mat κ μ), lat (G.map f) = (lat G).map f

def Neutral {E : Lin} [Tensor E] (k : SubField E) (e : SitedFieldEmbedding E K) : Prop :=
  ∀ ⦃ι : Type⦄ [Finite ι] ⦃X Y : E.Sub ι⦄, k X → k Y → red (e X ⊔ e Y) = red (e X) ⊔ red (e Y)

theorem Neutral.unimodular {E : Lin} [Tensor E] {k : SubField E} {e : SitedFieldEmbedding E K} (h : Neutral k e) {G : E.Sub κ} (c : k G) : Unimodular (e G) := fun _ _ f => by
  let x : Galois.Point E K.Res := { toLax := red.toLax.comp e.toLax, rk_eq := by simp, map_perm := by simp }
  have : red (e (G.map f)) = (red (e G)).map f := ((x.toPPoint k).toPartialFieldEmb fun _ _ X Y a b =>
    show _ ≤ rk (red (e X) ⊔ red (e Y)) by rw [← h a b, ← Hom.map_sup]; exact (x.rk_eq _).ge).map_map f c
  exact lat_map (by simpa using this)

theorem neutral_const : Neutral Data.const (.id K) := fun _ _ _ _ => red_sup_const

theorem unimodular_const (c : Data.const G) : Unimodular G := neutral_const.unimodular c

theorem len_inf_pow (Y Z : K.Mod ι) (w : Y ≲ Z := by within) (a : Apart (sub Q) Y := by sites) (b : Apart (sub Q) Z := by sites) :
    len (Y ⊓ (sub Q).pow ι) Z = rk Q * len Y Z := by
  rw [← fibreRank_lat, ← len_smul_right .., lat_smul, lat_smul, len_inf_of_le inf_le_right]

theorem len_tens (Y Z : K.Mod ι) (w : Y ≲ Z := by within) (a : Apart Y (sub G) := by sites) (b : Apart Z (sub G) := by sites) :
    len (Y.tens (sub G)) (Z.left κ) = len Y Z * rk G := by
  rw [← fibreRank_lat, ← len_product_left .., product_lat, product_lat, tens, tens, len_inf_of_le inf_le_right]

def packed (Φ : K.Sub (μ ⊕ Unit)) (A : K.Mod (ι × μ)) : K.Mod ι := pack (packAlong ι (sub Φ)) A

theorem packed_eq (A : K.Mod (ι × μ)) : packed Φ A = (sub (packAlong ι Φ)).relImage A := by rw [packed, pack, relImage, inf_comm, Hom.map_packAlong]

@[gcongr] theorem packed_mono (l : A ≤ B) : packed Φ A ≤ packed Φ B := pack_mono l

theorem packed_within (w : A ≲ B) : packed Φ A ≲ packed Φ B := by simpa only [packed_eq] using Within.rfl.relImage w

theorem lies_packed (o : On T Φ) (a : Lies T A) : Lies T (packed Φ A) := Class.pack _ (Class.packAlong _ (lies_sub.2 o)) a

section
variable (p : IsPacking Φ)
include p

theorem len_packed' (A B : K.Mod (ι × μ)) (w : A ≲ B := by within) : len (packed Φ A) (packed Φ B) = len (A ⊓ (sub (packBase Φ)).pow _) B := by
  have q := (p.hom sub).along ι
  rw [← len_inf_of_le (Z := B) inf_le_right, Hom.map_packBase]
  apply le_antisymm
  · rw [packed, packed, ← q.pack_inf_base A, ← q.pack_inf_base B, ← packed, ← packed, packed_eq, packed_eq]; exact len_relImage_le ..
  · simpa only [← q.unpack_pack, unpack, relPreimage, inf_comm, packed] using len_relPreimage_le (packAlong ι (sub Φ)) _ _ (packed_within (Φ := Φ) w)

theorem len_packed (A B : K.Mod (ι × μ)) (w : A ≲ B := by within) (a : Apart (sub Φ) A := by sites) (b : Apart (sub Φ) B := by sites) :
    Nat.card μ * len (packed Φ A) (packed Φ B) = len A B := by
  have := p.nonempty
  rw [len_packed' p .., len_inf_pow _ _ w (by unfold packBase; sites) (by unfold packBase; sites), p.rk_base,
    mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 Nat.card_pos.ne')]

theorem packed_product {Γ : K.Mod (μ ⊕ Unit)} (l : Γ ≤ sub Φ) (e : Γ.map .snd = ball 0) (a : Apart Y Γ := by sites) : packed Φ (Y ⊡ Γ.map .fst) = Y := by
  have rel {u} (m : u ∈ Y ⊡ Γ) : Sum.elim ((Mat.fst.right ι).app u) (fun i => u (i, .inr ())) ∈ packAlong ι (sub Φ) := mem_packAlong.2 fun i => by
    have := le_sub_span _ m
    rw [span_product, tens, Hom.map_inf, Lax.map_right] at this
    convert sub.mono (span_le_iff.2 l) (mem_right.1 this.2 i) with k; cases k <;> simp
  have y : (Y ⊡ Γ).map (Mat.snd.right ι) = Y.left Unit := by rw [← product_map _ a, e]; simp [twist_zero]
  rw [product_map _ a]
  refine le_antisymm (fun x m => ?_) fun x m => ?_
  · obtain ⟨_, ⟨u, m, rfl⟩, n⟩ := mem_pack.1 m
    rw [(((p.hom sub).along ι).eq_iff n (rel m)).1 rfl]
    simpa using mem_left.1 (y.le ⟨u, m, rfl⟩) ()
  · obtain ⟨u, n, e⟩ := y.ge (x := fun q => x q.1) (by simpa)
    exact mem_pack.2 ⟨_, ⟨u, n, rfl⟩, by convert rel n with i; simpa using (congrFun e (i, ())).symm⟩

theorem packed_left (c : Unimodular Φ) (a : Apart Y (sub Φ) := by sites) : packed Φ (Y.left μ) = Y := by
  have := packed_product (Y := Y) p (lat_le_sub Φ) (by rw [← c, p.target, lat_top])
  rw [← c, product_lat, p.packs.map_fst] at this
  refine .trans ?_ this
  rw [packed, ← ((p.hom sub).along ι).pack_inf_base]; congr 2; ext; simp [mem_pow]

theorem mem_iff_of_packing (c : Unimodular Φ) {x : μ → ι → _} {y : ι → _} (m : ∀ i, Sum.elim (fun k => x k i) (fun _ => y i) ∈ sub Φ) (a : Apart Y (sub Φ) := by sites) :
    y ∈ Y ↔ ∀ k, x k ∈ Y := by
  conv_lhs => rw [← packed_left p c a]
  exact (((p.hom sub).along ι).mem_pack_iff (x := fun q => x q.2 q.1) (mem_packAlong.2 m)).trans mem_left

end

end RankTwoForms.ValuedField.Hall
