import Gln.GaussianModel.TensorProducts.FibreProduct.Compositum.Places
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.JointVariety.Main
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Shtuka.HodgeSign

noncomputable section
namespace GaussianTensorProducts.Product
open GaussianFoundations GaussianFoundations.Galois Maass Filter Grand Grand.Volume FarHeightComposite FormsAsCovers FormsAsCovers.Graph FormsAsCovers.Graph.JointVariety FormsAsCovers.Powers.Shtuka
open GaussianFoundations.Laurent (Op Products OpHom)
open Grand.Variety (late)
open Grand.Lower (push)
open FormsAsCovers.Powers (Factor Compositum IsRuzsa)
open Chow (of)
open scoped Grand.Volume

attribute [local instance] ratField

namespace Fibre

theorem isRuzsa_neg {E E' : Type} [AddCommGroup E] [AddCommGroup E'] {m d} {Y : Numbers E' m} {Z : Numbers E d} {f : E →+ E'} (h : IsRuzsa Y Z f) :
    IsRuzsa (Y.comap (-.id _)) (Z.comap (-.id _)) f := fun P Q R p q t p0 q0 t0 => by
  have comm (x) : Chow.map (-.id _) (Chow.map f x) = Chow.map f (Chow.map (-.id _) x) := by
    simp only [← AlgHom.comp_apply, ← Chow.map_comp]; congr 2; ext; simp
  simp only [Numbers.comap_num, map_pow, map_add, comm]
  rw [Chow.map_of _ p.toric, Chow.map_of _ q.toric, Chow.map_of _ t.toric]
  exact h _ _ _ (p.comp _) (q.comp _) (t.comp _) (fun G => p0 (G.comp _)) (fun G => q0 (G.comp _)) fun G => t0 (G.comp _)

theorem isRuzsa_numbers {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {k : SubField Ω} [Exact k] {J : Type} [Fintype J] [DecidableEq J] {𝓕 : J → Factor}
    {φ : Powers.Flow k} (𝓚 : Compositum 𝓕 φ) {R} (𝓢 : 𝓚.smallness.Stable late (𝓚.ruler R)) {d : ℕ} (e : 𝓢.D = d) (j) :
    IsRuzsa (𝓚.numbers 𝓢 e) (𝓕 j).numbers (.single (fun j => (𝓕 j).E) j) := fun P Q T p q t p0 q0 t0 big => by
  have h := 𝓚.vol_le_ratio 𝓢 e j p q t p0 q0 t0 (div_pos big (by positivity))
  simp only [Volume.vol, Chow.of_add (Powers.isPolytope_lift q).toric t.toric, Chow.of_add (Powers.isPolytope_lift p).toric t.toric, Chow.of_add p.toric q.toric] at h
  rw [Chow.map_of _ p.toric, Chow.map_of _ q.toric]
  refine ((div_le_iff₀ (by positivity)).1 h).trans_eq ?_
  unfold Powers.lift; field_simp

variable {L : Lin} [World L] [Arith L]

theorem exists_sees (n : ℕ) [NeZero n] : ∃ 𝓖 : Grand.Setting L n, 𝓖.SeesLegs := by
  classical
  obtain ⟨⟨H, small⟩, ⟨μ⟩⟩ := And.intro (Growth.exists_isSmall L n) (inferInstance : Nonempty (Mirror (matrices L) n))
  obtain ⟨𝓗, sub, -⟩ := Graph.exists_setting (L := L) (n := n) {.second H, .first μ H} Set.countable_empty
  exact ⟨𝓗, H, μ, small, sub (by simp), sub (by simp)⟩

variable {J : Type} [Fintype J] [DecidableEq J] {r : J → ℕ} [∀ j, NeZero (r j)]

theorem of_compositum {𝓖 : ∀ j, Grand.Setting L (r j)} {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {k : SubField Ω} [Exact k] {φ : Powers.Flow k}
    [Variety.HasPoints (Op k.lin) (Op Ω)] [Algebra ℚ (Op Ω)] [Algebra ℚ (Op k.lin)] [RamanujanBound.IsHard k.lin] (𝓚 : Compositum (fun j => (𝓖 j).factor) φ) {R}
    (𝓢 : 𝓚.smallness.Stable late (𝓚.ruler R)) (e : 𝓢.D = (2 * half r : ℕ))
    (const : ∀ j (A : Ω.Sub (Unit ⊕ Unit)), k A → ∃ B, Sht.consts (matrices L) (r j) B ∧ 𝓚.emb j B = A) (legs : ∀ i j {Z : L.Sub (Unit ⊕ Unit)}, legField L (r i) Z →
      𝓚.emb i (Sht.leg₁ L (r i) Z) = 𝓚.emb j (Sht.leg₁ L (r j) Z) ∧ 𝓚.emb i (Sht.leg₂ L (r i) Z) = 𝓚.emb j (Sht.leg₂ L (r j) Z)) : Nonempty (Fibre L r) := by
  obtain ⟨Q, q, pos, big⟩ : ∃ Q, IsPolytope Q ∧ 0 ≤ Q ∧ 0 < Volume.vol (𝓚.numbers 𝓢 e) Q := ⟨∑ j, Powers.lift j (R j).Q,
    .sum fun j _ => Powers.isPolytope_lift (R j).polytope, Finset.sum_nonneg fun j _ _ => (R j).nonneg _, one_pos.trans_eq (𝓚.vol_ruler 𝓢 e).symm⟩
  let f : Exps r →+ Exps r := -.id _
  have ff (φ) : f (f φ) = φ := neg_neg φ
  have back : push f (push f Q) = Q := funext fun G => congrArg Q (AddMonoidHom.ext fun φ => congrArg G (ff φ))
  exact ⟨{
    𝓖, Ω, k, emb := 𝓚.emb, legs, counter := 𝓢.counter
    monos := JointVariety.comap (𝓚.monos 𝓢) f
    mono {j ψ a} h := show (𝓚.monos 𝓢).Mono (f _) _ by
      rw [show f (Pi.single j (-ψ)) = Pi.single j ψ by simp [f, Pi.single_neg]]
      exact 𝓚.mono_op 𝓢 (j := j) ⟨a, h, rfl⟩
    Y := (𝓚.numbers 𝓢 e).comap f
    counts := (JointVariety.counts _ 𝓢 e).comap f
    Q := push f Q
    polytope := q.comp _
    nonneg G := pos (G.comp f)
    big := (div_pos_iff_of_pos_right (by positivity)).1 (big.trans_eq ((Lower.vol_comap _ f (q.comp _)).trans (congrArg _ back)).symm)
    holds j := Holds.comap (f := f) (q.comp f) <| (congrArg (Holds _ · _ _) back).mpr (JointVariety.holds 𝓚 𝓢 e j (const j) q pos big)
    ruzsa j := isRuzsa_neg (isRuzsa_numbers 𝓚 𝓢 e j)
    variety s := by
      classical
      obtain ⟨M, sub⟩ := 𝓚.exists_model 𝓢 e (by rw [half]; omega) (s.image f)
      have back : f.comp (f.comp M.f) = M.f := AddMonoidHom.ext fun _ => ff _
      refine ⟨M.E, _, M.module, f.comp M.f, M.X, M.consts, _, fun φ m => ?_, by rw [JointVariety.comap_comap, back, M.numbers], M.covers, fun ψ => ?_⟩
      · exact (Set.mem_range.1 (sub (Finset.mem_image_of_mem f m))).imp fun _ e => (congrArg f e).trans (ff φ)
      exact (congrArg ((𝓚.monos 𝓢).Mono · _) (ff (M.f ψ))).mpr (𝓚.mono_unit 𝓢 _) }⟩

end Fibre

theorem nonempty_fibre (L : Lin) [World L] [Arith L] {J : Type} [Fintype J] [DecidableEq J] {r : J → ℕ} [∀ j, NeZero (r j)] (two : ∃ j, 2 ≤ r j) :
    Nonempty (Fibre L r) := by
  choose 𝓖 sees using fun j => Fibre.exists_sees (L := L) (r j)
  have : Nonempty J := two.nonempty
  obtain ⟨B, x, h⟩ := Powers.Shtuka.Base.exists_independent' 𝓖
  obtain ⟨i⟩ := this
  let σ := ((x i).emb.comp (Sht.consts _ _).incl).codRestrict (B.consts L) fun _ _ X => (x i).const (SubField.incl_mem _ X)
  have : RamanujanBound.IsHard (B.consts L).lin := .map σ.toEmb
  let _ := Variety.algebraAlong ℚ (OpHom.ofFEmb σ)
  let _ := Variety.algebraAlong ℚ (Variety.emb (Op (B.consts L).lin) (Op (B.Field L)))
  refine Fibre.of_compositum (𝓖 := 𝓖) (Powers.Shtuka.Base.total fun i => (x i).part (sees i)) (R := Classical.arbitrary _) (Classical.arbitrary _) (h.signed sees two _).1
    (fun j A => (x j).consts A) fun i j Z z => ?_
  obtain ⟨Z, -, rfl⟩ := (SubField.range_incl (Kbar L).field).ge (legField_le_closure L _ z)
  have w := Fibre.legField_eq (L := L) (r i) (r j) ▸ z
  exact ⟨((x i).emb_leg₁ z).trans ((x j).emb_leg₁ w).symm, ((x i).emb_leg₂ z).trans ((x j).emb_leg₂ w).symm⟩

end GaussianTensorProducts.Product
