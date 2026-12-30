import Gln.GaussianModel.Foundations.Nullstellensatz.Gates.FixedFields
import Gln.GaussianModel.Foundations.Nullstellensatz.Spins.Power
import Gln.GaussianModel.Foundations.Nullstellensatz.Constants.BaseConstants

noncomputable section
namespace GaussianFoundations.Nullstellensatz.Gates
open Equiv Galois Lin.Sub

variable {K L L' : Lin} [Tensor K] [Tensor L] [Tensor L'] {j : SitedFieldEmbedding K L} {j' : SitedFieldEmbedding K L'} {Z : L.Sub Unit} {Y : L'.Sub Unit} {S : Set Site} {g : Perm Site}

theorem turn_eq_iff {Θ} (h : IsPacking Θ) : turn Θ Z = Z ↔ rk (Θ ⊔ Z.pow _) ≤ rk Θ + rk Z := by
  have e : rk (turn Θ Z ⊓ Z) = rk (Θ ⊓ Z.pow _) := by
    rw [turn_eq_pack, pack, ← map_inf_comap, rk_map_eq (X := Θ ⊓ _ ⊓ _) fun x m z => h.injective.le ⟨m.1.1, z⟩]; congr 1; ext; simp [and_assoc, Unique.forall_iff]
  have r := rk_sup_add_inf Θ (Z.pow _); simp at r
  exact ⟨fun q => by rw [q, inf_idem] at e; linarith, fun l =>
    (eq_of_le_of_rk_le (inf_eq_right.1 (eq_of_le_of_rk_le inf_le_right (by linarith))) (rk_turn h Z).le).symm⟩

theorem turn_of_special (p : (⊤ : SubField K).HasPackings) (r : rk Y = rk Z) (h : ∀ C, rk (Z ⊓ j C) ≤ rk (Y ⊓ j' C)) {Θ} (i : IsPacking Θ) (D : K.Sub Unit)
    (z : Indep Z (j D)) (y : Indep Y (j' D)) (t : turn (j Θ) (Z ⊔ j D) = Z ⊔ j D) : turn (j' Θ) (Y ⊔ j' D) = Y ⊔ j' D := by
  obtain ⟨S, c, oz, oy, o⟩ := Site.exists_large ((eventually_on Z).and ((eventually_on Y).and (eventually_on (Θ ⊔ D.pow _))))
  obtain ⟨Φ, q, -⟩ := p (Unit ⊕ Unit); obtain ⟨g, f⟩ := exists_on_compl c Φ
  replace q := q.perm g; generalize perm g Φ = Φ at *
  have e {L : Lin} [Tensor L] (j : SitedFieldEmbedding K L) {Z : L.Sub Unit} (z : On S Z) :
      rk (j Θ ⊔ (Z ⊔ j D).pow _) = rk (Θ ⊔ D.pow _) + 2 * rk Z - 2 * rk (Z ⊓ j (pack Φ (Θ ⊔ D.pow _))) := by
    have s := rk_sup_add_inf (j (Θ ⊔ D.pow _)) (Z.pow _)
    rw [j.rk_eq] at s
    rw [Hom.map_pack, inf_comm, ← pow_unit Z, ← (q.hom _).packs.pack_inf_pow (On.indep_compl z (j.on f)).symm,
      (q.hom _).rk_pack ⟨S, (On S).inf (j.on o) ((On S).pow z), j.on f⟩, pow_unit, sup_comm Z]
    simp [sup_assoc, pow_sup] at s ⊢; linarith
  rw [turn_eq_iff (i.hom _)] at t ⊢
  rw [e j oz, z.rk_sup, j.rk_eq, j.rk_eq] at t; rw [e j' oy, y.rk_sup, j'.rk_eq, j'.rk_eq, r]; linarith [h (pack Φ (Θ ⊔ D.pow _))]

theorem lawSupportedIn_smul_ind_iff (p : 0 < rk Z) {b} : ((rk Z)⁻¹ • Flag.ind Z).LawSupportedIn (Set.Iic b) ↔ 1 ≤ b * rk Z := by
  simp only [Flag.lawSupportedIn_Iic_iff, Flag.smul_apply _ (inv_pos.2 p), Flag.ind_apply, div_inv_eq_mul]
  refine ⟨fun h => le_of_not_gt fun l => ?_, fun h t l => by rw [ite_eq_right (by nlinarith), ite_eq_right (by nlinarith)]⟩
  simpa [p.ne', not_le.2 one_pos, ← rk_eq_zero (a := Z)] using h _ ((lt_div_iff₀ p).2 l)

theorem rk_inf_of_pair [Complete L] [Complete L'] {P : Spins} (z : IsState (P.sites {0}) ((rk Z)⁻¹ • Flag.ind Z)) (y : IsState (P.sites {0}) ((rk Y)⁻¹ • Flag.ind Y))
    (oz : On (P.sites {0}) Z) (oy : On (P.sites {0}) Y) (h : ∀ C, P.IsTest 1 C →
      Flag.pair (P.statePower ((rk Z)⁻¹ • Flag.ind Z) 1) (img j.toEmb C) ≤ Flag.pair (P.statePower ((rk Y)⁻¹ • Flag.ind Y) 1) (img j'.toEmb C)) (C) :
    (rk Z)⁻¹ * rk (Z ⊓ j C) ≤ (rk Y)⁻¹ * rk (Y ⊓ j' C) := by
  obtain ⟨T, t, o⟩ := exists_on C
  have c (A) : (P.sites A).Countable := (Set.to_countable _).image _
  obtain ⟨g, f, d⟩ := Site.exists_move_off (c {0}) t (c (.Ici 1)) (Set.disjoint_image_of_injective P.site.injective (.preimage _ (by simp)))
  have := h (.ind (perm g C)) ⟨(Flag.isLat_class _).ind (On.compl (On.image o g) d), 0, 1, Flag.lawSupportedIn_Icc_iff.2 (by simp only [Flag.ind_apply]; grind)⟩
  rw [P.statePower_one z.bounded, P.statePower_one y.bounded, Flag.pair_smul_left _ _ (by simp), Flag.pair_smul_left _ _ (by simp)] at this
  rw [← (perm g).rk_eq (Z ⊓ _), ← (perm g).rk_eq (Y ⊓ _)]; simpa [On.fixed oz f, On.fixed oy f] using this

open Existence in
theorem _root_.GaussianFoundations.Nullstellensatz.noFlatSubspace : NoFlatSubspace := by
  obtain ⟨N, _, u, m⟩ := (isTrace_plain (R := ZMod 2) le_rfl).exists_model
  obtain ⟨_⟩ := nonempty_constants N
  obtain ⟨E, X, same, x⟩ := exists_signs m
  obtain ⟨E'', Θ, -, r, e⟩ := exists_general m
  have rep := represents_tri m
  obtain ⟨P, v, s, w, sites, vs, vw, sw⟩ : ∃ (P : Spins) (v s w : _), P.sites {0} = {v, s} ∧ v ≠ s ∧ v ≠ w ∧ s ≠ w := by
    obtain ⟨f, i, -⟩ := Site.exists_new (ℕ × Bool) Set.countable_empty
    exact ⟨⟨Bool, f, i⟩, f (0, false), f (0, true), f (1, true), by ext; simp [Spins.sites, eq_comm], by simp [i.eq_iff]⟩
  obtain ⟨c, oc, rc⟩ : ∃ c : Sp N, On {s} c ∧ rk c = 1 / 2 := by
    have h := gate_mem_small_tri (R := ZMod 2) (p := (s, 0)) (q := (s, 1)) (by simp)
    refine ⟨_, ⟨_, le_rfl, by simp, fun g f => (m.perm_fixedBy h g).trans (congrArg _ (moved_eq (S := {s}) ⟨within_gate_of_mem rfl rfl, .one⟩ f))⟩,
      m.rk_fixedBy h (Prod.ext ?_ (mul_one _)) (ite_eq_right fun e => by simpa [gate_apply_of_ne] using congr($e (.single (s, 0) 1) (s, 1)))⟩
    exact LinearEquiv.ext fun _ => Finsupp.ext (by simp [gate_apply_of_ne, add_assoc, CharTwo.add_self_eq_zero])
  have oz : On {v, s} (X v ⊔ E.j c) := (On _).sup (On.mono (x.on v) (by simp)) (On.mono (E.j.on oc) (by simp))
  have rz : rk (X v ⊔ E.j c) = 3 / 4 := by rw [(On.indep (x.on v) (E.j.on oc) (by simpa)).rk_sup, x.rk_eq, E.j.rk_eq, rc]; norm_num
  have pz : 0 < rk (X v ⊔ E.j c) := by simp [rz]
  have bd := (lawSupportedIn_smul_ind_iff pz (b := 4 / 3)).2 (by norm_num [rz])
  have z : IsState (P.sites {0}) ((rk (X v ⊔ E.j c))⁻¹ • Flag.ind (X v ⊔ E.j c)) := ⟨((Flag.isLat_class _).ind (sites ▸ oz)).smul (Flag.isLat_class _) _,
    ⟨_, Flag.lawSupportedIn_Icc_iff.2 ⟨by simp [Flag.smul_apply _ (inv_pos.2 pz), Flag.ind_apply], Flag.lawSupportedIn_Iic_iff.1 bd⟩⟩, by simp [Flag.mean_smul, pz.ne']⟩
  refine ⟨k N, _, inferInstance, P, E, _, rich_top₂ N, same, z, fun ⟨F, Y, flat, y, top, test⟩ => ?_⟩
  have py : 0 < rk Y := (rk_nonneg Y).lt_of_ne' fun h => by simpa [h] using y.mean
  have oy : On {v, s} Y := by simpa [Flag.smul_apply _ (inv_pos.2 py), Flag.ind_apply, py.ne', not_le.2 one_pos, sites] using y.on (rk Y)⁻¹
  replace test := rk_inf_of_pair z y (sites ▸ oz) (sites ▸ oy) (test 1)
  have ry : rk Y = 3 / 4 := by
    have := (test c).trans (mul_le_mul_of_nonneg_left (rk_mono inf_le_right) (by simp))
    rw [inf_eq_right.2 le_sup_right, rz, le_inv_mul_iff₀ py, E.j.rk_eq, F.j.rk_eq, rc] at this; linarith [(lawSupportedIn_smul_ind_iff py).1 (top _ bd)]
  have sp {Θ} := turn_of_special (Θ := Θ) (j := E.j) (j' := F.j) (rich_top₂ N).1 (ry.trans rz.symm) fun C => by simpa [rz, ry] using test C
  have up {γ} (h : γ ∈ upward _) (o : Within {v, w} γ) (t : turn (E.j (graphs (small (tri _)) u γ)) (X v) = X v) : turn (F.j (graphs (small (tri _)) u γ)) Y = Y := by
    have i := (rep.iso h).hom E.j.toHom
    simpa using sp (rep.iso h) ⊥ (by simp) (by simp) (by
      rw [Lax.map_bot, sup_bot_eq, turn_eq_pack, i.auto.pack_sup (by simp) (by simp), ← turn_eq_pack, ← turn_eq_pack, t,
        turn_of_indep i (On.indep (E.j.on (rep.on h o)) (E.j.on oc) (by simp [vs.symm, sw]))])
  have off (a b : Site) : ∀ s ∉ ({a, b} : Set _), swap a b s = s := by grind
  have ex (a b) := flat.turn_eq (by simp) (off a b) (m.turn_along (by simp) (off a b))
  have fix : perm (swap v w) Y = Y := by
    obtain ⟨A, σ, q, -⟩ := FlatTheory.amalgam E''.j flat
    have lift {γ} (h : γ ∈ upward _) : turn (A.j (Θ γ)) (σ Y) = σ Y ↔ turn (F.j (graphs (small (tri _)) u γ)) Y = Y := by
      rw [← σ.eq_iff, map_turn, e γ h, ← SitedFieldEmbedding.comp_apply, ← q]; rfl
    have mem (l : Fin 3) := swap_upward (R := ZMod 2) (p := (v, l)) (q := (w, l)) rfl
    have side (l) (n : 1 ≠ l) := up (mem l) (within_swap (by simp) (by simp)) (by rw [x.exchange v (by rfl), swap_apply_of_ne_of_ne] <;> simp [n])
    have mid := (lift (mem 1)).1 ((r.image A.j).turn_swap vw (σ.on (On.compl oy (by simp [vw.symm, sw.symm])))
      fun _ _ o l => (lift (gate_mem_upward l)).2 (up (gate_mem_upward l) o (x.gate v l)))
    rw [← ex, ← graphs_tri m (m.along_mem (by simp) (off v w)), both_apply,
      show along (swap v w) = swap (v, 0) (w, 0) * (swap (v, 1) (w, 1) * swap (v, 2) (w, 2)) from Equiv.ext fun (t, l) => by
        by_cases a : t = v <;> by_cases b : t = w <;> fin_cases l <;> simp [swap_apply_def, a, b, vw.symm], permute_mul, permute_mul,
      (rep.image F.j).turn_mul (mem 0) (mul_mem (mem 1) (mem 2)), (rep.image F.j).turn_mul (mem 1) (mem 2), side 2 (by simp), mid, side 0 (by simp)]
  have os : On {s} Y := On.mono (On.inter oy (fix ▸ On.image oy _)) (by simp [Set.subset_def, vs, vw, swap_apply_of_ne_of_ne vs.symm sw])
  have cw : On {w} (perm (swap s w) c) := by simpa using On.image oc (swap s w)
  have d : Disjoint ({v, s} : Set _) {w} := by simp [vw.symm, sw.symm]
  have h := m.along_mem (by simp) (off s w)
  have i := isPacking_graphOf (rank_of_isUnit (m.isUnit h))
  have t := sp i _ (On.indep oz (E.j.on cw) d) (On.indep oy (F.j.on cw) d) (by
    rw [sup_assoc, ← Hom.map_sup, turn_eq_pack, (i.hom _).auto.pack_sup (by simp) (by simp), ← turn_eq_pack, ← turn_eq_pack, ← map_turn, m.turn_along (by simp) (off s w),
      turn_of_indep (i.hom _) (On.indep (E.j.on (on_graphOf (m.mem_alg h (by simp) (both_mem (off s w))))) (x.on v) (by simp [vs, vw])),
      Hom.map_sup (perm _).toHom, ← perm_mul, swap_mul_self, perm_one, sup_comm _ c])
  rw [ex, Hom.map_sup] at t
  have := rk_mono (sup_le le_sup_left (le_sup_left.trans t.le))
  rw [(On.indep os (On.image os _) (by simpa)).rk_sup, (On.indep oy (F.j.on cw) d).rk_sup] at this; norm_num [ry, rc] at this

end GaussianFoundations.Nullstellensatz.Gates
