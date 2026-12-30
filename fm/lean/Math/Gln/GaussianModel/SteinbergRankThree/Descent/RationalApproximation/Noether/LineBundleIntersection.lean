import Gln.GaussianModel.RankTwo.TameSystems.GeneralSubspaces.GeneralSections
import Gln.GaussianModel.SteinbergRankThree.Descent.RationalApproximation.Noether.Intersection

namespace SteinbergRankThree.Descent.Noether
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties Filter Topology

theorem exists_double {Ω : Lin} [Tensor Ω] {k : SubField Ω} {X Z : Sys Ω} {V B G : Ω.Sub Unit} (x : k X.source) (z : k Z.source) (v : k V) (c : k G) (le : G ≤ V)
    (sub : (X * sys V B).IsSub k Z) : ∃ g W, (∃ S, (On S V ∧ On S B ∧ On S G) ∧ On Sᶜ (perm g V) ∧ On Sᶜ (perm g B) ∧ On Sᶜ (perm g G)) ∧
      IsSquare k (X * (sys G B * sys G B)) (Z * sys G B) (Z * sys G B) W ∧ (X * sys (V ⊓ perm g G ⊔ G ⊓ perm g V) (B ⊔ perm g B)).IsSub k W := by
  obtain ⟨R, r, rV, rB, rG⟩ := Site.exists_large ((eventually_on V).and ((eventually_on B).and (eventually_on G)))
  obtain ⟨N, A, S, s, d, oN, oA, rfl⟩ := X.exists_off r
  obtain ⟨P, lP, rfl⟩ : ∃ P, N ⊓ V ≤ P ∧ sys P (A ⊔ B) = Z := by
    obtain ⟨C, P, E, -, l, e, rfl⟩ := sub
    obtain ⟨g, a, b⟩ := sys_eq_iff.1 (e.trans (sys_mul_of_disjoint d.symm oN oA rV rB))
    exact ⟨perm g P, a ▸ (perm g).mono l, by rw [← b, sys_perm]⟩
  rw [Sys.source_mem_sys] at x z
  obtain ⟨T, t, dT, oV, oB, oG, oP⟩ : ∃ T : Set Site, T.Countable ∧ Disjoint S T ∧ On T V ∧ On T B ∧ On T G ∧ On (S ∪ T) P := by
    obtain ⟨T, t, o⟩ := exists_on P
    exact ⟨R ∪ T \ S, r.union (t.mono Set.sdiff_subset), Set.disjoint_union_right.2 ⟨d.symm, disjoint_sdiff_self_right⟩, On.inl rV, On.inl rB, On.inl rG,
      On.mono o (by grind)⟩
  clear rV rB rG d r sub
  obtain ⟨g, fix, dg⟩ := exists_perm_disjoint s t t dT.symm
  have image : g '' S = S := (Set.image_congr fix).trans (Set.image_id' S)
  have dS : Disjoint S (g '' T) := image ▸ (Set.disjoint_image_iff g.injective).2 dT
  have oV' := On.image oV g; have oB' := On.image oB g; have oG' := On.image oG g; have oP' := On.image oP g
  rw [Set.image_union, image] at oP'
  generalize g '' T = T' at *
  have lP' : N ⊓ perm g V ≤ perm g P := by simpa only [Hom.map_inf, On.fixed oN fix] using (perm g).mono lP
  have le' := (perm g).mono le
  have c' := k.perm_mem g c
  refine ⟨g, _, ⟨T, ⟨oV, oB, oG⟩, by sites, by sites, by sites⟩, ⟨N ⊓ (G ⊓ perm g G), P ⊓ perm g G, perm g P ⊓ G, A ⊔ (B ⊔ perm g B),
    ⟨k.inf x (k.inf c c'), k.inf z c', k.inf (k.perm_mem g z) c, by order, by order⟩, ?_, ?_, ?_, rfl⟩, ?_⟩
  · rw [← sys_mul oN oA (by sites) (by sites), ← sys_mul_of_disjoint dg oG oB oG' oB', sys_perm]
  · rw [← sup_assoc, ← sys_mul oP (by sites) (by sites) (by sites), sys_perm]
  · rw [sup_comm B, ← sup_assoc, ← sys_mul oP' (by sites) (by sites) (by sites), ← sys_perm g P, Hom.map_sup, On.fixed oA fix]
  rw [sys_mul oN oA (by sites) (by sites)]
  refine Sys.isSub_sys (k.inf x (Class.sup _ (k.inf v c') (k.inf c (k.perm_mem g v)))) ?_ _
  rw [Indep.inf_sup (by sites) (by sites)]
  exact sup_le_sup (by order) (by order)

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] {𝓕 : Varieties Ω (Fin 2)} {X Y Z : ∀ n, Sys (Ω n)}

theorem box_of_size (x : 𝓕.Over X) (h : ∀ᶠ n in 𝓕.𝒰, (X n).size = (X n).rank) : 𝓕.Box X 0 := by
  have ⟨r, d⟩ := x.rational (a := 0) fun i Λ => x.tilt_le Λ.cast_nonneg <| h.mono fun n h => by
    have : (X n).source ⊓ (X n).kernel = ⊥ := rk_eq_zero.1 (by
      simp only [Sys.size, Sys.rank, exc] at h; linarith [rk_sup_add_inf (X n).source (X n).kernel])
    simp [Height.tilt, this, tiltHt_neutral (𝓕.mul_unit_nonneg_for_price Λ.cast_nonneg n)]
  exact (r.even_zero fun i => (d i).antisymm (deg_nonneg ..)).box (i := 0) (by simp)

theorem _root_.SteinbergRankThree.Descent.Inverse.gen (h : Inverse 𝓕 X Y Z) : Gen 𝓕 (X * Y) Z := ⟨⟨(h.left.mul h.right).over, h.box.rational.over, h.share⟩, h.sub⟩

theorem exists_square [∀ n, Complete (Ω n)] (h : Inverse 𝓕 X Y Z) :
    ∃ G W, 𝓕.Box G 0 ∧ Square 𝓕 (X * (G * G)) (Z * G) (Z * G) W ∧ 𝓕.cls (Z * G) + 𝓕.cls (Z * G) ≼ 𝓕.cls W + 𝓕.cls (X * (G * G)) := by
  obtain ⟨V, B, rfl⟩ : ∃ V B : ∀ n, (Ω n).Sub Unit, (fun n => sys (V n) (B n)) = Y := ⟨_, _, funext fun n => (Y n).sys_source⟩
  have x := h.left; have y := h.right; have z := h.box.rational
  obtain ⟨G, general, triv⟩ := y.exists_section (R := fun _ => ∅) (by simp) (by simp [on_univ])
  have ideal := general.ideal y.over
  have r := ideal.rational y one_pos
  have alike : Alike 𝓕 (fun n => sys (G n) (B n)) fun n => sys (V n) (B n) := ⟨r.over, y.over, by simpa using ideal.share⟩
  obtain ⟨g, all⟩ := Filter.skolem.1 <| (x.over.and (y.over.and (z.over.and (general.const.and (general.le.and h.sub))))).mono
    fun n ⟨x, y, z, c, l, s⟩ => exists_double x.source z.source (Sys.over_sys.1 y).1 c l s
  obtain ⟨W, all⟩ := Filter.skolem.1 all
  simp only [eventually_and] at all
  obtain ⟨off, square, sub⟩ := all
  have a := (((Alike.refl x.over).mul alike).trans h.gen.1).mul (.refl r.over)
  rw [mul_assoc] at a
  have q := Square.of_sides (W := W) square a a
  refine ⟨_, W, box_of_size r.over (triv.mono fun _ h => by simp [h.2]), q, ?_⟩
  have y' : 𝓕.Rational fun n => sys (perm (g n) (V n)) (perm (g n) (B n)) := by simpa using y
  have copy := (general.copy g).ideal y'.over
  have cls := general.cls_eq y y' copy off
  have prod : ∀ᶠ n in 𝓕.𝒰, sys (V n) (B n) * sys (V n) (B n) = sys (V n ⊓ perm (g n) (V n)) (B n ⊔ perm (g n) (B n)) :=
    off.mono fun n ⟨S, a, b⟩ => by rw [← sys_mul a.1 a.2.1 b.1 b.2.1, sys_perm]
  have sum := (one_mul (1 : ℝ) ▸ y.over.isSubsystem.mul copy (off.mono fun n ⟨S, a, b⟩ => ⟨S, by tauto⟩)).sup
    (ideal.mul y'.over.isSubsystem (off.mono fun n ⟨S, a, b⟩ => ⟨S, by tauto⟩))
  set J := fun n => sys (V n ⊓ perm (g n) (G n) ⊔ G n ⊓ perm (g n) (V n)) (B n ⊔ perm (g n) (B n))
  have j : 𝓕.Rational J := sum.rational ((y.mul y).congr prod) one_pos
  have b : Alike 𝓕 J _ := ⟨j.over, y.over.mul y.over, sum.share.congr' (prod.mono fun n e => by simp only [Pi.mul_apply, e]; simp [J])⟩
  have gen : Gen 𝓕 (X * J) W := ⟨((Alike.refl x.over).mul (b.trans (alike.mul alike).symm)).trans q.bot, sub⟩
  refine ((h.le.add h.le).add (.of_le (gen.incl.cls_le gen.left (q.rational (z.mul r) (z.mul r))))).congr ?_
  simp only [cls_mul x j, cls, cls_mul z r, cls_mul x (r.mul r), cls_mul r r, sys_perm]
  module

end SteinbergRankThree.Descent.Noether
