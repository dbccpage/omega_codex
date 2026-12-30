import Gln.GaussianModel.SteinbergRankThree.Surface.Polarisation
import Gln.GaussianModel.SteinbergRankThree.Surface.Polarisation.FittingExpressions
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.VarietyTheory
noncomputable section
namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset

variable {Ω : Lin} [Tensor Ω] {ι : Type} [Fintype ι]

theorem Stars.exists_partition_pack {Φ : Ω.Sub (ι × Unit ⊕ Unit)} [Nonempty ι] (h : IsPacking Φ) : ∃ Q : Partition Ω ι,
    (∀ C : Class Ω, C Φ → Q.In C) ∧ (∀ i, 0 < rk (Q i)) ∧ ∀ X : ι → Ω.Sub Unit, (∀ i, Indep (X i) Φ) → pack Φ (Lin.Sub.pi X) = Q.mix X := by
  classical
  let E (i : ι) : Ω.Sub (ι × Unit) := .pi fun j => if j = i then ⊤ else ⊥
  have m (C : Class Ω) i : C (E i) := C.pi fun j => by split_ifs; exacts [C.top, C.bot]
  have r i : rk (pack Φ (E i)) = 1 / Fintype.card ι := by
    simpa [E, rk_pi, apply_ite rk, h.packs.pack_bot] using h.excess_pack_eq_div_card (.of_apart (m _ i)) .bot_left
  have key (X : ι → Ω.Sub Unit) (o : ∀ i, Indep (X i) Φ) (s : Finset ι) :
      pack Φ (.pi fun j => if j ∈ s then X j else ⊥) = s.sup fun i => X i ⊓ pack Φ (E i) := by
    induction s using Finset.induction with
    | empty => simp [h.packs.pack_bot]
    | insert i s n e =>
      have a : E i ⊓ (X i).pow _ = .pi fun j => if j = i then X j else ⊥ := by
        rw [show (X i).pow (ι × Unit) = .pi fun _ => X i by ext; simp [Unique.forall_iff], ← pi_inf]
        congr! 2 with j; split_ifs <;> simp [*]
      have b (p : ι → Prop) [DecidablePred p] : Indep (.pi fun j => if p j then X j else ⊥) (packBase Φ) :=
        (Indep.of_apart (Class.packBase _ (Indep.of_apart (Class.pi _ fun j => by split_ifs; exacts [o j, Class.bot _])).symm.apart)).symm
      rw [sup_insert, ← e, inf_comm, ← pow_unit (Q := X i), ← h.packs.pack_inf_pow (o i).symm, a, ← h.packs.pack_sup (b _) (b _), ← pi_sup]
      congr! 3 with j; by_cases j = i <;> simp [*]
  refine ⟨⟨fun i => pack Φ (E i), by simpa [h.packs.pack_top] using (key (fun _ => ⊤) (by simp) univ).symm, by simp [r]⟩,
    fun C c i => C.pack c (m C i), fun i => (r i).trans_gt (by positivity), fun X o => ?_⟩
  simp only [Partition.mix, pow_unit]
  exact .trans (by simp) (key X o univ)

variable [Complete Ω]

namespace Hodge.Polarised.Finite
variable {V : Polarised Ω} {M B : Ω.Sub Unit}

theorem of_relImage {N K : ι → Ω.Sub Unit} (x : ∀ i, V.Finite (sys (N i) (K i))) (l : ∀ i, K i ≤ N i) {R : Ω.Sub (ι × Unit ⊕ Unit)} (r : V.const R)
    (e : R.relImage (.pi K) = B) (m : V.const M) (p : 0 < exc M B) : V.Finite (sys M B) := by
  have ov i := Sys.over_sys.1 (x i).over
  obtain ⟨S, cs, om, or, o⟩ := Site.exists_large ((eventually_on M).and ((eventually_on R).and
    (eventually_all.2 fun i => (eventually_on (N i)).and (eventually_on (K i)))))
  obtain ⟨Φ, h, c, f⟩ : ∃ Φ : Ω.Sub (Option ι × Unit ⊕ Unit), IsPacking Φ ∧ V.const Φ ∧ On Sᶜ Φ :=
    let ⟨Φ, h, c⟩ := V.packings (Option ι × Unit); let ⟨g, f⟩ := exists_on_compl cs Φ; ⟨_, h.perm g, V.const.perm_mem g c, f⟩
  obtain ⟨Q, i, pos, mx⟩ := Stars.exists_partition_pack h
  let N' (j : Option ι) := j.elim ⊤ N
  let K' (j : Option ι) := j.elim ⊥ K
  let R' := R.comap (.pull (Sum.elim (fun a => (some a.1, ())) fun _ => (none, ()))) ⊓ .pi N'
  have on j : On S (N' j) := Option.rec (Class.top _) (o · |>.1) j
  have ok j : On S (K' j) := Option.rec (Class.bot _) (o · |>.2) j
  have ob : On S B := e ▸ Class.relImage _ or (Class.pi _ (o · |>.2))
  have y : ∀ j, V.Finite (sys (N' j) (K' j)) := Option.rec one x
  have off {X : Ω.Sub Unit} (o : On S X) : Q.Off X := (i _ f).off_compl o
  have z : 0 < (sys (Q.mix N') (Q.mix K')).rank := by
    rw [Sys.rank_sys, Q.excess_mix₂ (off <| on ·) (off <| ok ·)]
    exact sum_pos (fun j _ => mul_pos (pos j) (Sys.over_sys.1 (y j).over).2.2) univ_nonempty
  replace y := mix (p := fun j => rk (Q j) * (sys (N' j) (K' j)).rank / _)
    ⟨Q, N', K', i _ c, rfl, fun j => ⟨off (on j), off (ok j), rfl, (div_mul_cancel₀ _ z.ne').symm⟩⟩ y
  have key : Q none ⊓ (Q.mix K' ⊔ pack Φ R') = Q none ⊓ B := by
    have a {X} (o : On S X) : pack Φ (.pi fun j : Option ι => j.elim X fun _ => ⊥) = Q none ⊓ X := by
      rw [mx _ (Option.rec (On.indep_compl o f) (fun _ => .bot_left) ·)]; simp [Partition.mix, Finset.sup_univ_eq_iSup, iSup_option, inf_comm]
    rw [← a ob, ← inf_top_eq (Q none), ← a (Class.top _), ← mx _ fun j => On.indep_compl (ok j) f, ← h.packs.pack_sup
      (On.indep_compl (Class.pi _ ok) (Class.packBase _ f)) (On.indep_compl (Class.inf _ (Class.comap _ or) (Class.pi _ on)) (Class.packBase _ f)),
      ← h.packs.pack_inf, ← e]
    congr 1; ext w
    simp only [Lin.Sub.mem_inf, Lin.Sub.mem_pi, Lin.Sub.mem_sup, Lin.Sub.mem_comap, Option.forall, Option.elim, K', N', Lin.Sub.mem_top,
      Lin.Sub.mem_bot, true_and, mem_relImage, Lin.Sub.Rel, funext_iff, Pi.zero_apply]
    constructor
    · rintro ⟨u, a, ⟨a0, ak⟩, b, ⟨br, -⟩, s⟩
      obtain rfl := funext s
      refine ⟨⟨fun j => -a (some j.1, j.2), fun j => neg_mem (ak j), ?_⟩, u⟩
      convert br; ext (j | j) <;> simp [a0, neg_eq_of_add_eq_zero_right (u _ _)]
    · rintro ⟨⟨a, ak, ar⟩, u⟩
      refine ⟨u, fun j => j.1.elim 0 (-a ⟨·, j.2⟩), ⟨fun _ => rfl, fun j => neg_mem (ak j)⟩, fun j => j.1.elim (w j) (a ⟨·, j.2⟩),
        ⟨?_, fun j => l j (ak j)⟩, ?_⟩
      · convert ar; ext (j | j) <;> simp
      · rintro ⟨_ | j, _⟩ <;> simp [u]
  replace key : M ⊓ Q none ⊓ (Q.mix K' ⊔ pack Φ R') = M ⊓ Q none ⊓ B := by rw [inf_assoc, key, inf_assoc]
  have n := V.const.inf m (i _ c none)
  have b : (sys M B).Over V.const V.field := Sys.over_sys.2 ⟨m, e ▸ Class.relImage _ (V.le r) (Class.pi _ (ov · |>.2.1)), p⟩
  refine (y.piece n (C := pack Φ R') (V.const.pack c (V.const.inf (V.const.comap r) (Class.pi _ (Option.rec (Class.top _) (ov · |>.1) ·))))
    (inf_le_of_right_le (inf_eq_right.1 ((Q.mix_inf_event_unit N' none).trans (top_inf_eq _)))) (mx _ (fun j => On.indep_compl (on j) f) ▸ pack_mono inf_le_right) ?_).of_covers
      b fun W w Λ t => ?_
  · rw [excess_eq_rank_sub_rank_inf₂, key, ← excess_eq_rank_sub_rank_inf₂, excess_inf_eq_mul_rk₂ om ob (i _ f none)]; exact mul_pos p (pos _)
  rw [Sys.hull_mul_congr n w.1 t key, ← sup_bot_eq B, ← sys_mul om ob (i _ f none) (Class.bot _), sup_bot_eq, mul_right_comm,
    Sys.hull_mul_const ⟨V.packings, V.swaps.mono le_rfl V.le⟩ (b.top.mul w).1 (Sys.over_const (i _ c none) fun h => by simpa [h] using pos none) t]
  simp

theorem of_adjoin {I : Type*} {N K : I → Ω.Sub Unit} (x : ∀ i, V.Finite (sys (N i) (K i))) (l : ∀ i, K i ≤ N i) (b : V.const.toClass.adjoin K B)
    (m : V.const M) (p : 0 < exc M B) : V.Finite (sys M B) :=
  let ⟨_, g, _, r, e⟩ := Class.adjoin_iff_pi.1 b; of_relImage (x <| g ·) (l <| g ·) r e m p

end Hodge.Polarised.Finite

namespace Surface.Var
variable [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} (v : S.Var) {U : Level G} (u : S.nhd ∈ 𝓝ˢ (U : Set G))
  {A N : Ω.Sub Unit}

theorem finite_of_exprAt (a : v.exprAt U A) (n : v.const N) (p : 0 < exc N A) : (v.polarised U u).Finite (sys N A) :=
  .of_adjoin (N := fun i : v.Leaf U => i.frame.space) (fun i => .of_width (V := v.polarised U u) (width_pad i.mem i.fits i.ne_zero i.fixes))
    (fun _ => Frame.K_le ..) a n p

theorem finite_pad {T ψ} (m : T ∈ v.frames) (f : U.Fixes ψ) (w : S.bound * ψ.peak ≤ T.width) (p : 0 < (v.pad T ψ).rank) :
    (v.polarised U u).Finite (v.pad T ψ) := v.finite_of_exprAt u (v.exprAt_K u m f w) (v.const_space m) (p.trans_eq (Sys.rank_sys ..))

theorem exists_near_finite (a : v.fieldAt U A) {ε : ℝ} (e : 0 < ε) :
    ∃ B, v.fieldAt U B ∧ dist A B < ε ∧ ∀ N, v.const N → 0 < exc N B → (v.polarised U u).Finite (sys N B) :=
  let ⟨B, b, d⟩ := v.exists_near_exprAt u a e; ⟨B, v.exprAt_le U b, d, fun _ => v.finite_of_exprAt u b⟩

end Surface.Var
end SteinbergRankThree
