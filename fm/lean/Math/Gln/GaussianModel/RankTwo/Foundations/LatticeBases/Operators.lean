import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.SmithForm

noncomputable section
namespace RankTwoForms.ValuedField
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology
open Maass.Reduction.ValuationRanks.Valuations (pol HasValue)

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ μ ν : Type} [Finite ι] [Finite κ] [Finite μ] [Finite ν] {M N : K.Mod ι} {Z : K.Mod κ}
  {A : K.Sub ι} {t : ℝ}

def _root_.GaussianFoundations.Lin.Map.act (a : K.Map ι κ) (M : K.Mod ι) : K.Mod κ := (sub.onMap a).image M

def _root_.GaussianFoundations.Lin.Map.submodulePreimage (a : K.Map ι κ) (Z : K.Mod κ) : K.Mod ι := (sub.onMap a).preimage Z

section
variable (a b : K.Map ι κ)

@[simp] theorem span_onMap_sub : span.onMap (sub.onMap a) = a := Lin.Map.graph_injective (by simp only [← Hom.map_graph, span_sub])
@[simp] theorem core_onMap_sub : core.onMap (sub.onMap a) = a := Lin.Map.graph_injective (by simp only [← Hom.map_graph, core_sub])
@[simp] theorem twist_onMap_sub (t) : (twist t).onMap (sub.onMap a) = sub.onMap a := Lin.Map.graph_injective (by simp only [← Hom.map_graph, twist_sub])
theorem act_eq_relImage (M : K.Mod ι) : a.act M = (sub a.graph).relImage M := by rw [Hom.map_graph]; rfl
theorem preact_eq_relPreimage (Z : K.Mod κ) : a.submodulePreimage Z = (sub a.graph).relPreimage Z := by rw [Hom.map_graph]; rfl
theorem mem_act {y} : y ∈ a.act M ↔ ∃ x ∈ M, sub.onMap a x = y := Lin.Map.mem_image
theorem mem_preact {x} : x ∈ a.submodulePreimage Z ↔ sub.onMap a x ∈ Z := Lin.Map.mem_preimage
theorem act_le_iff {a : K.Map ι κ} : a.act M ≤ Z ↔ M ≤ a.submodulePreimage Z := Lin.Map.image_le_iff
@[gcongr] theorem act_mono (h : M ≤ N) : a.act M ≤ a.act N := Lin.Map.image_mono _ h
@[gcongr] theorem preact_mono (a : K.Map κ ι) (h : M ≤ N) : a.submodulePreimage M ≤ a.submodulePreimage N := Lin.Map.preimage_mono _ h
@[gcongr] protected theorem Within.act (h : M ≲ N) (a : K.Map ι κ) : a.act M ≲ a.act N := Within.rfl.relImage h
@[gcongr] protected theorem Within.submodulePreimage_mono (h : M ≲ N) (a : K.Map κ ι) : a.submodulePreimage M ≲ a.submodulePreimage N := Within.rfl.relPreimage h
protected theorem Comm.act (h : M ≋ N) (a : K.Map ι κ) : a.act M ≋ a.act N := ⟨h.1.act a, h.2.act a⟩
@[simp] theorem act_sub (A : K.Sub ι) : a.act (sub A) = sub (a.image A) := sub.map_image.symm
@[simp] theorem preact_sub (A : K.Sub κ) : a.submodulePreimage (sub A) = sub (a.preimage A) := sub.map_preimage.symm
@[simp] theorem act_bot : a.act ⊥ = ⊥ := Lin.Map.image_bot _
@[simp] theorem span_act (M : K.Mod ι) : span (a.act M) = a.image (span M) := by rw [act_eq_relImage, Hom.map_relImage, span_sub]; rfl
@[simp] theorem core_act (M : K.Mod ι) : core (a.act M) = a.image (core M) := by rw [act_eq_relImage, Hom.map_relImage, core_sub]; rfl
@[simp] theorem span_preact (Z : K.Mod κ) : span (a.submodulePreimage Z) = a.preimage (span Z) := by rw [preact_eq_relPreimage, Hom.map_relPreimage, span_sub]; rfl
@[simp] theorem core_preact (Z : K.Mod κ) : core (a.submodulePreimage Z) = a.preimage (core Z) := by rw [preact_eq_relPreimage, Hom.map_relPreimage, core_sub]; rfl
@[simp] theorem act_twist (t) (M : K.Mod ι) : a.act (twist t M) = twist t (a.act M) := by simp only [act_eq_relImage, Hom.map_relImage, twist_sub]

@[simp] theorem preact_twist (t) (Z : K.Mod κ) : a.submodulePreimage (twist t Z) = twist t (a.submodulePreimage Z) := by
  simp only [preact_eq_relPreimage, Hom.map_relPreimage, twist_sub]

theorem act_ball (t : ℝ) : a.act (ball t) = twist t (a.act (ball 0)) := by rw [← act_twist, twist_ball, add_zero]
theorem act_sup (M N : K.Mod ι) : a.act (M ⊔ N) = a.act M ⊔ a.act N := Lin.Map.image_sup ..
theorem act_inf_preact (M : K.Mod ι) (Z) : a.act (M ⊓ a.submodulePreimage Z) = a.act M ⊓ Z := Lin.Map.image_inf_preimage ..
theorem preact_act (M : K.Mod ι) : a.submodulePreimage (a.act M) = M ⊔ sub a.ker := (Lin.Map.preimage_image ..).trans (by simp)
@[simp] theorem act_comp (c : K.Map κ μ) (M : K.Mod ι) : (c.comp a).act M = c.act (a.act M) := by simp [Lin.Map.act]
@[simp] theorem act_mul (a b : K.Map ι ι) (M : K.Mod ι) : (a * b).act M = a.act (b.act M) := act_comp b a M
@[simp] theorem act_one (M : K.Mod ι) : (1 : K.Map ι ι).act M = M := by simp [Lin.Map.act]
@[simp] theorem act_zero (M : K.Mod ι) : (0 : K.Map ι κ).act M = ⊥ := by simp [Lin.Map.act]
@[simp] theorem act_ofMat (f : Mat ι κ) (M : K.Mod ι) : (Lin.Map.ofMat f).act M = M.map f := by simp [Lin.Map.act]
@[simp] theorem act_scalarMap (t) (M : K.Mod ι) : (scalarMap t).act M = twist t M := by rw [act_eq_relImage, graph_scalarMap, twist_eq_relImage]
@[simp] theorem act_prod (c : K.Map μ ν) (M : K.Mod ι) (Y) : (a.prod c).act (M.prod Y) = (a.act M).prod (c.act Y) := by simp [Lin.Map.act]
@[simp] theorem act_pi (a : μ → K.Map ι κ) (M : μ → K.Mod ι) : (Lin.Map.pi a).act (.pi M) = .pi fun i => (a i).act (M i) := by simp [Lin.Map.act]
@[simp] theorem act_left (M : K.Mod ι) : (a.left μ).act (M.left μ) = (a.act M).left μ := by simp [Lin.Map.act]
@[simp] theorem act_right (M : K.Mod ι) : (a.right μ).act (M.right μ) = (a.act M).right μ := by simp [Lin.Map.act]
theorem act_add_le (M : K.Mod ι) : (a + b).act M ≤ a.act M ⊔ b.act M := by simp [Lin.Map.act, Lin.Map.image_add_le]
@[simp] theorem act_neg (M : K.Mod ι) : (-a).act M = a.act M := by ext; rw [mem_act, neg_surjective.exists]; simp [mem_act]
theorem act_sub_le (M : K.Mod ι) : (a - b).act M ≤ a.act M ⊔ b.act M := by simpa [sub_eq_add_neg] using act_add_le a (-b) M

theorem move_act (g) (M : K.Mod ι) : move g (a.act M) = ((perm g).onMap a).act (move g M) := by
  rw [act_eq_relImage, act_eq_relImage, Hom.map_relImage, move_sub, (perm g).map_graph]

theorem len_act_act (M N : K.Mod ι) (w : M ≲ N ⊔ sub a.ker := by within) : len (a.act M) (a.act N) = len M (N ⊔ sub a.ker) := by
  have i : GraphIso a.graph a.ker ⊤ _ _ := ⟨by simp, (relPreimage_bot _).symm, rfl, rfl⟩
  simpa only [act_eq_relImage, Lax.map_top, inf_top_eq] using (i.hom sub).len_relImage' M N

theorem len_act_le (M N : K.Mod ι) (w : M ≲ N := by within) : len (a.act M) (a.act N) ≤ len M N := len_relImage_le _ M N w

end

variable {a b : K.Map ι κ} {a' : K.Res.Map ι κ}

protected theorem Lies.act {S} (m : Lies S M) (h : (On S).HasMap a) : Lies S (a.act M) := act_eq_relImage a M ▸ (Lies S).relImage (lies_sub.2 h) m

protected theorem Lies.lies_submodulePreimage {S} (m : Lies S Z) (h : (On S).HasMap a) : Lies S (a.submodulePreimage Z) :=
  preact_eq_relPreimage a Z ▸ (Lies S).relPreimage (lies_sub.2 h) m

theorem act_congr (h : span M ≤ (a - b).ker) : a.act M = b.act M := by
  have (x) (m : x ∈ M) : sub.onMap a x = sub.onMap b x := by simpa [sub_eq_zero] using span_le_iff.1 h m
  ext; simp only [mem_act]; grind

theorem act_projAlong {C} (i : IsCompl A C) (e : M ⊓ sub A ⊔ M ⊓ sub C = M) : (projAlong i).act M = M ⊓ sub A := by
  conv_lhs => rw [← e, act_sup, act_congr (b := 1) (fun x m => by simp_all [sub_eq_zero]),
    act_congr (M := M ⊓ sub C) (b := 0) (fun x m => by simp_all)]
  simp

theorem exists_proj_act (M : K.Mod ι) (A : K.Sub ι) : ∃ e : K.Map ι ι, (∀ x, e x ∈ A) ∧ (∀ x ∈ A, e x = x) ∧ e.act M = M ⊓ sub A :=
  let ⟨_, i, e⟩ := exists_summand M A
  ⟨projAlong i, by simp, by simp, act_projAlong i e⟩

theorem inf_preact_act (h : Disjoint (span (M ⊔ N)) a.ker) : M ⊓ a.submodulePreimage (a.act N) = M ⊓ N := by
  have z : sub a.ker ⊓ (M ⊔ N) = ⊥ := by rw [← span_eq_bot, Hom.map_inf, span_sub, h.symm.eq_bot]
  have e := sup_inf_assoc_of_le (sub a.ker) (le_sup_right : N ≤ M ⊔ N)
  rw [z, sup_bot_eq] at e
  conv_rhs => rw [← e, inf_left_comm, inf_sup_self, inf_comm, ← preact_act]

theorem act_inf' (h : Disjoint (span (M ⊔ N)) a.ker) : a.act (M ⊓ N) = a.act M ⊓ a.act N := by rw [← inf_preact_act h, act_inf_preact]

theorem len_act' (h : Disjoint (span (M ⊔ N)) a.ker) (w : M ≲ N := by within) : len (a.act M) (a.act N) = len M N := by
  rw [len_act_act a M N, ← preact_act, len_congr_right (inf_preact_act h)]

theorem vol_act' (h : Disjoint (span M) a.ker) (w : M ≋ N := by within) : vol (a.act M) (a.act N) = vol M N := by
  rw [vol, len_act' (by simpa [← w.span_eq]) w.1, len_act' (by simpa [← w.span_eq]) w.2, vol]

section
variable (i : Function.Injective a)
include i

theorem act_inf (M N : K.Mod ι) : a.act (M ⊓ N) = a.act M ⊓ a.act N := act_inf' (by simp [a.injective_iff.1 i])
theorem act_le_act_iff : a.act M ≤ a.act N ↔ M ≤ N := by rw [act_le_iff, preact_act, a.injective_iff.1 i]; simp
theorem act_within_act_iff : a.act M ≲ a.act N ↔ M ≲ N := exists_congr fun _ => by rw [← act_twist, act_le_act_iff i]
theorem len_act (M N : K.Mod ι) (w : M ≲ N := by within) : len (a.act M) (a.act N) = len M N := len_act' (by simp [a.injective_iff.1 i])
theorem vol_act (M N : K.Mod ι) (w : M ≋ N := by within) : vol (a.act M) (a.act N) = vol M N := vol_act' (by simp [a.injective_iff.1 i])
theorem freeRk_act (M : K.Mod ι) : freeRk (a.act M) = freeRk M := by simp [freeRk, a.rk_image_eq _ i]

theorem gens_act (M N : K.Mod ι) : gens (a.act M) (a.act N) = gens M N := gens_eq_of_len fun t _ => by rw [← act_twist, ← act_sup, len_act i _ _]
theorem rkLead_act (M : K.Mod ι) (t N) : rkLead (a.act M) t (a.act N) = rkLead M t N := by rw [rkLead, ← act_twist, gens_act i, freeRk_act i, rkLead]

end

theorem pol_eq_rk_fib (a : K.Map ι κ) : pol red.toSpec a = Nat.card ι - rk (fib (a.submodulePreimage (ball 0))) := by
  rw [Reduction.ValuationRanks.Valuations.pol_eq, ← fib_lat, ← fib_map _ (lat_le_ball _), ← fib_inf_ball (a.submodulePreimage _), lat, ← ball_prod, Hom.map_graph]
  congr 3; ext; simp only [mem_map_fst, rel_inf, rel_prod]; simp [mem_preact, and_comm]

theorem pol_le_iff : pol red.toSpec a ≤ 0 ↔ a.act (ball 0) ≤ ball 0 := by
  rw [pol_eq_rk_fib, act_le_iff, ← fib_eq_top, sub_nonpos]; exact ⟨fun h => eq_of_le_of_rk_le le_top (by simpa), fun h => by simp [h]⟩

theorem exists_hasValue (h : a.act (ball 0) ≤ ball 0) : ∃ a', HasValue red.toSpec a a' := Reduction.ValuationRanks.Valuations.exists_value (pol_le_iff.2 h)

theorem act_le_ball (h : HasValue red.toSpec a a') (l : M ≤ ball t) : a.act M ≤ ball t := by
  grw [l, act_ball, pol_le_iff.1 h.pol_eq.le]; simp

theorem fib_act (h : HasValue red.toSpec a a') (l : M ≤ ball 0) : fib (a.act M) = a'.image (fib M) := by
  set G := sub a.graph ⊓ M.comap .fst
  have f : G.map .fst = M := by simp [G, map_inf_comap]
  have s : G.map .snd = a.act M := by rw [act_eq_relImage, relImage, inf_comm]
  have b : G ≤ ball 0 := by rw [← ball_prod]; exact le_inf (map_le_iff.1 (f.trans_le l)) (map_le_iff.1 (s.trans_le (act_le_ball h l)))
  have g := rel_le_iff.1 ((fib_le_red (Y := G) inf_le_left).trans h.le)
  rw [← s, fib_map _ b]; conv_rhs => rw [← f, fib_map _ b]
  ext; simp only [Lin.Map.mem_image, mem_map_fst, mem_map_snd, Lin.Map.rel_graph] at g ⊢; grind

theorem image_lead_le (h : HasValue red.toSpec a a') (t) (M : K.Mod ι) : a'.image (lead t M) ≤ lead t (a.act M) := by
  rw [lead, ← fib_inf_ball, ← fib_act h inf_le_right, lead, ← act_twist]; gcongr; exact inf_le_left

theorem act_ball_eq_iff (h : HasValue red.toSpec a a') : a.act (ball 0) = ball 0 ↔ Function.Surjective a' := by
  rw [← (act_le_ball h le_rfl).ge_iff_eq, ← fib_eq_top, fib_act h le_rfl]; simp [a'.surjective_iff]

theorem act_lat (h : HasValue red.toSpec a a') (i : Function.Injective a') (A : K.Sub ι) : a.act (lat A) = lat (a.image A) :=
  eq_lat_of_rk (le_lat_iff.2 ⟨by simp, act_le_ball h (by simp)⟩) (by simpa [fib_act h, a'.rk_image_eq _ i] using a.rk_image_le A)

theorem act_eq_of_sub_one {a : K.Map ι ι} (h : (a - 1).act M ≤ twist t M) (p : 0 < t) (w : M ≲ ball 0 := by within) : a.act M = M := by
  have x := act_add_le (a - 1) 1 M; have y := act_sub_le a (a - 1) M
  rw [sub_add_cancel, act_one] at x; rw [sub_sub_cancel, act_one] at y
  exact (x.trans (sup_le (h.trans (twist_le M p.le)) le_rfl)).antisymm (nakayama (y.trans (sup_le_sup_left h _)) p w)

theorem _root_.Maass.GraphIso.exists_bijective {L : Lin} [Tensor L] [Complete L] [IsRich L] {R : L.Sub (ι ⊕ ι)} {E F} (i : GraphIso R ⊥ E ⊥ F) :
    ∃ a : L.Map ι ι, Function.Bijective a ∧ R ≤ a.graph := by
  have h := rich_top (Ω := L)
  obtain ⟨C, -, c⟩ := h.exists_isCompl (X := E) auxiliaryOperator_top; obtain ⟨D, -, d⟩ := h.exists_isCompl (X := F) auxiliaryOperator_top
  obtain ⟨S, -, j⟩ := h.exists_graphIso (E := C) (F := D) trivial trivial trivial trivial bot_le bot_le
    (by linarith [i.rk_sub, rk_add_of_isCompl c, rk_add_of_isCompl d])
  have f : (R ⊔ S).map .fst = ⊤ := by rw [Lin.Sub.map_sup, i.source, j.source, c.sup_eq_top]
  have r := rk_sup_le R S
  rw [← rk_map_fst_add R, ← rk_map_fst_add S, ← rk_map_fst_add (R ⊔ S), f, i.source, j.source, i.slack, j.slack] at r
  refine ⟨.ofGraph _ f (rk_eq_zero.1 (le_antisymm (by simpa [rk_add_of_isCompl c] using r) (by simp))), ?_, by simp⟩
  rw [Function.Bijective, Lin.Map.injective_iff_surjective _ rfl, and_self, Lin.Map.surjective_iff, Lin.Map.range, Lin.Map.image, Lin.Map.graph_ofGraph,
    relImage_top, Lin.Sub.map_sup, i.target, j.target, d.sup_eq_top]

theorem exists_act_lat (c : core M = ⊥) (r : rk A = rk (span M)) : ∃ a : K.Map ι ι, Function.Bijective a ∧ a.act (lat A) = M := by
  obtain ⟨b⟩ := nonempty_basis (M := M) (E := A) (by simpa [freeRk, c])
  obtain ⟨a, i, l⟩ := (c ▸ b.iso).exists_bijective
  have l := rel_le_iff.1 (sub.mono l)
  have k (x) (m : x ∈ lat A) := b.sub_iso.mem_source.1 m.1
  refine ⟨a, i, .trans ?_ b.up_lat⟩
  ext; simp only [mem_act, Basis.up, mem_relImage, Hom.map_graph, Lin.Map.rel_graph] at l ⊢; grind

theorem exists_act_lat_fresh {S U : Set Site} (c : core M = ⊥) (r : rk A = rk (span M)) (cS : S.Countable) (cU : U.Countable) (m : Lies S M) (o : On S A) :
    ∃ a : K.Map ι ι, Function.Bijective a ∧ a.act (lat A) = M ∧ ∃ T, T.Countable ∧ Disjoint S T ∧ Disjoint U T ∧ On (S ∪ T) a.graph := by
  obtain ⟨a, i, e⟩ := exists_act_lat c r
  obtain ⟨g, T, f, h⟩ := exists_perm_fresh cS cU a.graph
  exact ⟨_, (perm g).onMap_bijective i, by simpa [move_act, Lies.fixed m f, On.fixed o f] using congr(move g $e), T, by simpa using h⟩

theorem exists_act_lat_off {U : Set Site} (n : U.Countable) (m : Lies Uᶜ M) (w : M ≲ ball 0 := by within) :
    ∃ a : K.Map ι ι, Function.Bijective a ∧ a.act (lat (span M)) = M ∧ On Uᶜ a.graph := by
  obtain ⟨S, l, c, m⟩ := Lies.exists_countable m
  obtain ⟨a, i, e, T, -, -, d, o⟩ := exists_act_lat_fresh (core_eq_bot w) rfl c n m (Lies.span m)
  exact ⟨a, i, e, by sites⟩

end RankTwoForms.ValuedField
