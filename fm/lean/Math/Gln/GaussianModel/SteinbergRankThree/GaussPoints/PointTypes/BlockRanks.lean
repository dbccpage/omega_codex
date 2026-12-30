import Gln.GaussianModel.SteinbergRankThree.GaussPoints.OrderCalculus.Defs
import Gln.GaussianModel.MaassForms.RichFields.RichSubfields

noncomputable section
namespace SteinbergRankThree.Gauss
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField Hodge
open scoped ENNReal NNReal

variable {F Ω : Lin} [Tensor F] [Tensor Ω] {k : SubField F} {B : Fibre k} {ι : Type} [Finite ι] {Φ : F.Sub (ι ⊕ Unit)} {X : F.Sub ι}

theorem rk_inf_comap_of_packing (p : IsPacking Φ) (X : F.Sub ι) : rk (Φ ⊓ X.comap .fst) = rk (pack Φ X) := by
  have e : rk (Φ ⊓ X.comap .fst ⊓ ker .snd) + rk (pack Φ X) = rk (Φ ⊓ X.comap .fst) := Ranked.rank_exact ..
  rw [inf_right_comm, p.injective] at e; simpa using e.symm

theorem point_pack (x : Galois.Point F Ω) (p : IsPacking Φ) (q : IsPacking (x Φ)) (i : Indep X Φ) : x (pack Φ X) = pack (x Φ) (x X) := by
  have r : rk (pack (x Φ) (x X)) = rk (pack Φ X) := by rw [p.rk_pack i, q.rk_pack (x.indep i), x.rk_eq]
  have e : x (Φ ⊓ X.comap .fst) = x Φ ⊓ (x X).comap .fst := eq_of_le_of_rk_le (le_inf (x.mono inf_le_left) (x.le_comap inf_le_right)) (by
    rw [x.rk_eq, rk_inf_comap_of_packing p, rk_inf_comap_of_packing q, r])
  refine (eq_of_le_of_rk_le ?_ (by rw [x.rk_eq, r])).symm
  rw [pack, ← e, map_le_iff]; exact x.le_comap (map_le_iff.1 le_rfl)

theorem Fibre.HasPackings.exists_test (pk : B.HasPackings) (X : F.Sub ι) (Y) : ∃ t, ∃ c ≥ 0, ∀ z : B.Pt, exc (z.j Y) (z.x X) = c * z.type t := by
  obtain _ | _ := isEmpty_or_nonempty ι
  · exact ⟨(⊥, ⊥), 0, le_rfl, fun z => (excess_eq_zero₂.2 fun x _ => Subsingleton.elim 0 x ▸ zero_mem _).trans (zero_mul _).symm⟩
  obtain ⟨Φ, p, m, q⟩ := pk ι
  obtain ⟨S, s, x⟩ := exists_on X
  obtain ⟨T, t, y⟩ := exists_on Y
  obtain ⟨g, -, o⟩ := exists_perm_off (s.union t) (Class.top (On (L := F) _) (ι := Unit)) Φ
  refine ⟨(pack (perm g Φ) X, pack (perm g (B.c Φ)) Y), Nat.card ι, by positivity, fun z => ?_⟩
  have e : z.j (perm g (B.c Φ)) = z.x (perm g Φ) := by rw [z.x.map_perm, z.const m, z.j.map_perm]
  have q : IsPacking (z.x (perm g Φ)) := e ▸ (q.perm g).hom z.j.toHom
  have o' := z.x.on o
  have x' := z.x.on x
  have y' := z.j.on y
  rw [mul_comm, ← div_eq_iff (mod_cast Nat.card_pos.ne'), ← q.excess_pack_eq_div_card (X := z.j Y) (X' := z.x X) (by sites) (by sites),
    ← point_pack z.x (p.perm g) q (X := X) (by sites), ← e, ← Hom.map_pack]; rfl

theorem Fibre.HasPackings.exists_excess_eq (pk : B.HasPackings) (X X' : F.Sub ι) :
    ∃ (t : _) (d : ℝ), ∃ c ≥ 0, ∀ z : B.Pt, exc (z.x X) (z.x X') = c * z.type t + d := by
  obtain ⟨t, c, p, h⟩ := pk.exists_test (X.prod X') (ker (.fst + .snd))
  refine ⟨t, rk X - rk (ker (.fst + .snd) : B.κ.Sub (ι ⊕ ι)), c, p, fun z => ?_⟩
  have a : rk ((z.x X).prod (z.x X') ⊓ ker (.fst + .snd)) + rk (((z.x X).prod (z.x X')).map (.fst + .snd)) = rk ((z.x X).prod (z.x X')) := Ranked.rank_exact ..
  have b : z.j (ker (.fst + .snd) : B.κ.Sub (ι ⊕ ι)) = Lin.Sub.ker (.fst + .snd) := by simp
  rw [← Lin.Sub.sup_eq_map, rk_prod, inf_comm, z.x.rk_eq X] at a
  rw [← h, excess_eq_rank_sub_rank_inf₂ (z.j _), z.j.rk_eq, b, Lax.map_prod, exc]; linarith

theorem Fibre.HasPackings.excess_le_of_type_le (pk : B.HasPackings) {z z' : B.Pt} (l : z.type ≤ z'.type) (X : F.Sub ι) (Y) :
    exc (z.x X) (z.j Y) ≤ exc (z'.x X) (z'.j Y) := by
  obtain ⟨t, c, p, h⟩ := pk.exists_test X Y
  rw [excess_swap₂, excess_swap₂ (z'.j Y), h, h]; simpa using mul_le_mul_of_nonneg_left (l t) p

theorem Fibre.HasPackings.leOn (pk : B.HasPackings) {z z' : B.Pt} (l : z.type ≤ z'.type) (s) : z.LeOn s z' := fun _ _ C g X _ => by
  simpa only [Lax.map_pi, Galois.Point.map_perm] using pk.excess_le_of_type_le l (pi fun i => perm (g i) (C i)) X

theorem Fibre.HasPackings.fibre (pk : B.HasPackings) (z : B.Pt) : z.fibre.HasPackings := fun ι _ _ =>
  (pk ι).imp fun _ ⟨p, m, q⟩ => ⟨p, m, show IsPacking (z.x _) from z.const m ▸ q.hom z.j.toHom⟩

end SteinbergRankThree.Gauss
