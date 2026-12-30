import Gln.GaussianModel.Varieties.Descent.SpinStates.RationalMarks
import Gln.GaussianModel.Varieties.Descent.SpinStates.BalancedLimit
import Gln.GaussianModel.Varieties.Descent.SingleSpinFrame
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2000
noncomputable section
namespace GaussianVarieties.Descent
open GaussianCohomology Formula GaussianFoundations.Laurent
open GaussianFoundations (Site)

theorem exists_frame_off {T : Set Site} (c : T.Countable) : ∃ e : Frame, Disjoint T (.range e) :=
  let ⟨e, i, n⟩ := Site.exists_new ℕ c; ⟨⟨e, i⟩, Set.disjoint_right.2 (Set.forall_mem_range.2 n)⟩

section
variable {F U J κ : Type} [OpField F] [OpField U] {φ : F →ₒ U} {T : Set Site} {X : Submodule U U} {θ : Uˣ}

theorem lies_inv (l : Lies T θ.1) : Lies T θ⁻¹.1 := l.of fun g e => θ.eq_inv_of_mul_eq_one_left (by rw [← e, ← smul_mul', θ.mul_inv, smul_one])
theorem lies_img {f : U} (a : Lies T X) (b : Lies T f) : Lies T (img X f) := a.of₂ b (by simp +contextual)
theorem img_inf_unit (X Y : Submodule U U) : img (X ⊓ Y) θ = img X θ ⊓ img Y θ := by simp only [img_unit]; rfl

def localRing (T : Set Site) (m : J → Submodule U U) : Subring U := (lying U T ⊓ ⨅ j, keeping (m j)).copy {x | Lies T x ∧ ∀ j, x ∈ keeping (m j)}
  (Set.ext fun _ => and_congr .rfl Subring.mem_iInf.symm)

theorem exists_rational_sum [Fintype κ] [Countable J] (m : κ → Option J → Submodule U U) (θ : κ → Uˣ) (rat : ∀ k j, IsRat φ (img (m k j) (θ k))) (le : ∀ k j, m k j ≤ m k none)
    (small : ∀ k, Fintype.card κ * rdim U (m k none) ≤ 1) {T : κ → Set Site} (c : ∀ k, (T k).Countable) (l : ∀ k, Lies (T k) (m k) ∧ Lies (T k) (θ k).1) {e : Frame}
    (d : ∀ k, Disjoint (T k) (.range e)) : ∃ (μ : Option J → F) (u v : κ → U), (∀ j, μ j * μ j = μ j ∧ Lies (⋃ k, T k ∪ .range e) (μ j)) ∧ Pairwise (u · * v · = 0) ∧
      (∀ k, ∃ a b, u k = θ k * φ a ∧ v k = φ b * (θ k)⁻¹.1) ∧ ∀ k, Part (fun j => U ∙ φ (μ j)) (m k) (u k) (v k) ∧ Lies (T k ∪ .range e) (u k) ∧
        Lies (T k ∪ .range e) (v k) ∧ ∀ j, Commute (v k * u k) (φ (μ j)) ∧ Lies (T k ∪ .range e) (v k * u k * φ (μ j)) := by
  choose n _ eq using rat
  have mono {X Y : Submodule F F} [Module.Finite F Y] (l : along φ.toRingHom X ≤ along φ.toRingHom Y) : X ≤ Y := fun x m =>
    let ⟨_, p⟩ := exists_projects Y; p.mem_iff.2 (φ.injective ((map_mul ..).trans ((p.along _).mul (l (Ideal.mem_map_of_mem _ m)))))
  obtain ⟨μ, u, v, a, b, h⟩ := exists_sum n (fun k j => mono (by rw [eq, eq]; exact img_mono (le k j))) (fun k => by rw [← rdim_along_eq φ.toRingHom, eq, rdim_img_unit]; exact small k) c
    (fun k j => (lies_img ((l k).1.apply j) (l k).2).of fun g e => by rw [← eq, copy_along] at e; exact (mono e.le).antisymm (mono e.ge)) d
  refine ⟨μ, fun k => θ k * φ (u k), fun k => φ (v k) * (θ k)⁻¹.1, a, fun k l n => by simpa [mul_assoc] using congrArg ((θ k).1 * φ · * (θ l)⁻¹.1) (b n),
    fun _ => ⟨_, _, rfl, rfl⟩, fun k => ?_⟩
  obtain ⟨p, x, y, z⟩ := h k
  have o := (l k).2.mono (Set.subset_union_left (t := .range e))
  refine ⟨.conj (by simpa only [along_span, eq] using! p.along φ.toRingHom), (lying U _).mul_mem o (φ.lies_iff.2 x), (lying U _).mul_mem (φ.lies_iff.2 y) (lies_inv o), fun j => ?_⟩
  rw [mul_assoc (φ _), Units.inv_mul_cancel_left, ← map_mul, ← map_mul]
  exact (z j).imp (·.map φ) φ.lies_iff.2
end

variable {F R κ : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] {S : Blocks} [Nonempty S.ι] {γ : Germs F R} {L : ℕ} {r : ℝ}
local notation "𝕌" => UltraPower R γ.filter

theorem Probe.exists_unit {K : Heart.Bundle R S.width} (P : Probe K γ.n L) (h : ∀ a ≤ L, Small γ.emb.toOpHom r (P.marks γ.filter (a : ℕ))) (small : (L + 1) * r ≤ 1) :
    rdim 𝕌 (P.total γ.filter none) ≤ (L + 1) * r ∧
      ∃ θ : 𝕌ˣ, ∀ j, IsRat γ.emb.toOpHom (img (P.total _ j) θ.1) ∧ ∀ a ≤ L, IsRat γ.emb.toOpHom (img (P.marks _ (a : ℕ) j) θ.1) := by
  have ke a j := P.actions_keep (𝒰 := γ.filter) (T := ∅) (by simp) j (P.v.ops_subset (.inr ⟨a, rfl⟩))
  have eq a j := ((P.v.valid.projects a).img_eq (ke a j)).trans (P.marks_eq a j).symm
  refine ⟨(Var.sum_rdim_img_eq_rdim P.v.valid (ke · none) fun _ m => P.sum_degrees m.1).ge.trans ((Finset.sum_le_card_nsmul _ _ r fun a m => by
    rw [eq]; exact (h a (Finset.mem_range_succ_iff.1 m)).1).trans_eq (by simp)), ?_⟩
  choose dim θ rat using fun a : Fin (L + 1) => h a a.is_le
  obtain ⟨T, c, l⟩ := exists_lies (θ · |>.1)
  obtain ⟨e, d⟩ := exists_frame_off (P.countable.union c)
  obtain ⟨μ, u, v, -, orth, rational, part⟩ := exists_rational_sum (fun a : Fin (L + 1) => P.marks γ.filter (a : ℕ)) θ rat
    (fun _ _ => lim_mono fun _ => inf_le_inf_left _ (Real.cond_mono _ le_top)) (fun a => by grw [dim]; simpa) (fun _ => P.countable.union c)
    (fun a => ⟨(P.lies_marks _).mono Set.subset_union_left, (l.apply a).mono Set.subset_union_right⟩) fun _ => d
  let ψ := ∑ a : Fin (L + 1), (P.v.var γ.filter).e (a : ℕ) * u a
  obtain ⟨p, pr⟩ := exists_projects (P.total γ.filter none)
  obtain ⟨w, near⟩ := Marked.exists_unit (p - 1) ψ
  have inj {x} (m : x ∈ P.total γ.filter none) (z : x * ψ = 0) : x = 0 := (P.sum_degrees m.1).symm.trans <| (Finset.sum_range _).trans <| Finset.sum_eq_zero fun a _ => by
    have e := (part a).1.inv ((eq (a : ℕ) none).le (mul_mem_img m))
    rw [← e, ← mul_eq_zero_of_left z (v a), Finset.mul_sum, Finset.sum_mul,
      Fintype.sum_eq_single a fun b n => by simp [mul_assoc, orth n], mul_assoc x]
  rw [inj (x := Marked.proj (p - 1) ψ) (pr.eq_pre.ge Marked.proj_left) Marked.proj_right, norm_zero, norm_le_zero_iff] at near
  have same {x} (m : x ∈ P.total γ.filter none) : x * w = x * ψ := by
    rw [← sub_eq_zero, ← mul_sub, ← (Marked.mul_proj (a := p - 1) (b := p - 1) (v := x) (.id _)).2 ⟨pr.eq_pre.le m, pr.eq_pre.le m⟩, mul_assoc, RingHom.id_apply, near, mul_zero]
  have one j (a : Fin (L + 1)) : IsRat γ.emb.toOpHom (img (P.marks _ (a : ℕ) j) w.1) := by
    obtain ⟨x, -, e, -⟩ := rational a
    convert (rat a j).img x using 1
    rw [img_img]
    refine SetLike.coe_injective (Set.image_congr fun y m => ?_)
    replace m := (P.marks_eq _ j).le m
    refine (same ⟨m.1.1, (P.total_none.ge m.1.1).2⟩).trans (.trans ?_ (congrArg (y * ·) e))
    rw [← (P.v.valid.projects _).mul m.2]
    simp only [ψ, mul_assoc y, Finset.mul_sum _ _ (Var.e ..), ← mul_assoc (Var.e ..), P.v.valid.1]; simp [Fin.val_inj]
  refine ⟨w, fun j => ⟨?_, fun a l => one j ⟨a, by omega⟩⟩⟩
  convert Finset.sup_induction (s := .univ) (p := IsRat γ.emb.toOpHom) .bot (fun _ a _ => a.sup) fun a _ => one j a
  refine le_antisymm (img_le.2 fun x m => ?_) (Finset.sup_le fun a _ => img_mono ((P.marks_eq ..).trans_le inf_le_left))
  rw [← P.sum_degrees m.1, Finset.sum_range, Finset.sum_mul, Finset.sup_univ_eq_iSup]
  exact sum_mem fun a _ => Submodule.mem_iSup_of_mem a (mul_mem_img ((eq _ j).le (mul_mem_img m)))

variable {K : Heart.Probes R S.width} (P : Rig K γ.n L) (l : Set Site) (Y : κ → Submodule (UltraPower R γ.filter) (UltraPower R γ.filter))

structure Big where
  O : Set Site
  countable : O.Countable
  subset : P.sites ⊆ O
  μ : Option S.Spot → F
  marks (j) : μ j * μ j = μ j ∧ Lies (O ∪ l) (μ j)
  (u v : Fin 3 → 𝕌)
  p : Fin 3 → F
  p_eq (k) : γ.emb (p k) = v k * u k
  inside : P.Inside (O ∪ l) (γ.emb <| μ ·) u v
  own : Lies O (u 2) ∧ Lies O (v 2) ∧ ∀ j, Lies O (v 2 * u 2 * γ.emb (μ j))
  small : ‖v 2‖ < 1
  sub (k) : ∃ ι a b, Part (fun j => 𝕌 ∙ γ.emb (μ j)) (P.mid.total γ.filter · ⊓ Y k) a b ∧ Lies (O ∪ l) a ∧ Lies (O ∪ l) b ∧ γ.emb ι = b * u 2
  quot (k) : ∃ π, letI B := localRing (O ∪ l) fun j => 𝕌 ∙ γ.emb (μ j)
    γ.emb π ∈ B ∧ v 2 * u 2 * γ.emb π = γ.emb π ∧ γ.emb π * v 2 = 0 ∧ (∀ x ∈ P.mid.total γ.filter none ⊓ Y k, x * u 2 * γ.emb π = 0) ∧
      ∀ g ∈ localRing (O ∪ l) (P.mid.total γ.filter), (∀ x ∈ Y k, x * g = 0) → ∃ y ∈ B, y * (v 2 * u 2) = y ∧ u 2 * y = 0 ∧ γ.emb π * y = v 2 * g * u 2

set_option maxHeartbeats 1000000 in
theorem exists_big [Fintype κ] (small : Fintype.card (Fin 3 ⊕ κ ⊕ κ) * ((L + 1) * r) ≤ 1) (hx : Small γ.emb.toOpHom r (P.src.marks γ.filter 0))
    (hy : Small γ.emb.toOpHom r (P.tgt.marks γ.filter 0)) (hM : ∀ a ≤ L, Small γ.emb.toOpHom r (P.mid.marks γ.filter (a : ℕ))) {Z : Set Site} (cZ : Z.Countable) (sub : l ⊆ Z)
    (d : Disjoint P.sites Z) (lY : ∀ k, Lies (P.sites ∪ l) (Y k)) (rat : ∀ θ : 𝕌ˣ, Lies lᶜ θ.1 →
      (∀ j, IsRat γ.emb.toOpHom (img (P.mid.total _ j) θ.1) ∧ ∀ a ≤ L, IsRat γ.emb.toOpHom (img (P.mid.marks _ (a : ℕ) j) θ.1)) →
        ∀ k, IsRat γ.emb.toOpHom (img (P.mid.total _ none ⊓ Y k) θ.1)) : ∃ B : Big P l Y, Disjoint B.O Z := by
  have r0 : 0 ≤ r := le_trans realModuleDim_nonneg hx.1
  have three : 3 * ((L + 1) * r) ≤ 1 := le_trans (by gcongr; simp) small
  obtain ⟨dim, θ, hM⟩ := P.mid.exists_unit hM (by linarith)
  obtain ⟨e, de⟩ := exists_frame_off (P.countable.union cZ)
  have dO : Disjoint (P.sites ∪ .range e) Z := d.union_left (de.mono_left Set.subset_union_right).symm
  have lf k : Lies P.sites (P.family k) := by
    fin_cases k; exacts [(P.src.lies_marks _).mono fun _ m => .inl (.inl m), (P.tgt.lies_marks _).mono fun _ m => .inl (.inr m), P.mid.lies_total.mono fun _ => .inr]
  obtain ⟨θ, lθ, rθ, rM⟩ : ∃ θ : Fin 3 → 𝕌ˣ, (∀ k, Lies (P.sites ∪ zone e {0}) (θ k).1) ∧ (∀ k j, IsRat γ.emb.toOpHom (img (P.family k j) (θ k).1)) ∧
      ∀ j, ∀ a ≤ L, IsRat γ.emb.toOpHom (img (P.mid.marks _ (a : ℕ) j) (θ 2).1) := by
    obtain ⟨x, rx⟩ := hx.2
    obtain ⟨y, ry⟩ := hy.2
    obtain ⟨g, fix, o⟩ := exists_moved (![x, y, θ] · |>.1) P.countable (e := piece 0 e) (de.mono Set.subset_union_left (Set.range_comp_subset_range _ e))
    have f {X : Submodule 𝕌 𝕌} {θ : 𝕌} (l : Lies P.sites X) (r : IsRat γ.emb.toOpHom (img X θ)) : IsRat γ.emb.toOpHom (img X (g • θ)) := by
      rw [← l.fixed fix, ← copy_img]; exact r.smul g
    exact ⟨(![x, y, θ] · |>.map (MulDistribMulAction.toMonoidHom 𝕌 g)), zone_one (l := e) 0 ▸ o.apply, fun k j => f ((lf k).apply j) (by fin_cases k; exacts [rx j, ry j, (hM j).1]),
      fun j a l => f (((P.mid.lies_marks _).apply j).mono fun _ => .inr) ((hM j).2 a l)⟩
  replace rat := rat (θ 2) ((lθ 2).mono (dO.mono (Set.union_subset_union_right _ zone_subset) sub).subset_compl_right) fun j => ⟨rθ 2 j, rM j⟩
  let T (b : Bool) z := P.sites ∪ (bif b then l else ∅) ∪ zone e z
  have sT b z : T b z ⊆ P.sites ∪ .range e ∪ l := by have := zone_subset (l := e) (s := z); clear * - this; cases b <;> grind
  have cT b z := ((P.countable.union (Set.countable_range e)).union (cZ.mono sub)).mono (sT b z)
  have dT b z k (h : Disjoint z {k}) : Disjoint (T b z) (.range (piece k e)) :=
    .union_left (de.mono (Set.union_subset_union_right _ (by cases b; exacts [bot_le, sub])) (Set.range_comp_subset_range _ e)) (zone_one (l := e) k ▸ zone_disjoint h)
  have up {b z z'} (h : z ⊆ z') : T b z ⊆ T true z' := Set.union_subset_union (Set.union_subset_union_right _ (by cases b <;> simp)) (zone_mono h)
  replace lθ k b z (h : {0} ⊆ z) : Lies (T b z) (θ k).1 := (lθ k).mono (Set.union_subset_union Set.subset_union_left (zone_mono h))
  replace lf k b z : Lies (T b z) (P.family k) := (lf k).mono fun _ m => .inl (.inl m)
  replace lY k z : Lies (T true z) (Y k) := (lY k).mono Set.subset_union_left
  have proj k : ∃ q x, q = θ 2 * γ.emb x * (θ 2)⁻¹.1 ∧ Projects q (P.mid.total _ none ⊓ Y k) ∧ q ∈ lying 𝕌 (T true {0, 1}) := by
    obtain ⟨X, _, eq⟩ := rat k
    obtain ⟨x, p⟩ := exists_projects X
    obtain ⟨g, fix, o⟩ := exists_moved x (cT true {0}) (dT _ _ 1 (by decide))
    replace p := (p.along γ.emb.toRingHom).smul g
    rw [eq, (lies_img (lies_inf (X := P.mid.total _ none) ((lf 2 ..).apply none) (lY k _)) (lθ 2 _ _ le_rfl)).fixed fix] at p
    refine ⟨_, g • x, rfl, ?_, mul_mem (mul_mem (lθ 2 _ _ (by decide)) (γ.emb.lies_iff.2 (o.mono (by rw [← zone_one, Set.union_assoc, zone_union]; rfl)))) (lies_inv (lθ 2 _ _ (by decide)))⟩
    rw [show γ.emb (g • x) = _ from map_smul γ.emb.toOpHom g x]
    exact ⟨mul_assoc (θ 2).1 .. ▸ Ideal.mul_mem_left _ _ ((img_unit _).le p.mem), fun m => by rw [← mul_assoc, ← mul_assoc, Units.mul_inv_eq_iff_eq_mul]; exact p.mul (mul_mem_img m)⟩
  choose q x eq pr lq using proj
  have le j : P.mid.total γ.filter j ≤ P.mid.total _ none := inf_le_left.trans P.mid.total_none.ge
  have lq' k := sub_mem (one_mem _) (lq k)
  obtain ⟨μ, u, v, marks, orth, rational, part⟩ := exists_rational_sum (φ := γ.emb.toOpHom)
    (Sum.elim P.family (Sum.elim (fun k j => P.mid.total _ j ⊓ Y k) fun k j => img (P.mid.total _ j) (1 - q k))) (Sum.elim θ fun _ => θ 2)
    (by
      rintro (k | k | k) j
      · exact rθ k j
      · convert (rθ 2 j).inf (rat k) using 1
        exact (congrArg (img · _) (show P.mid.total γ.filter j ⊓ Y k = _ by rw [← inf_assoc, inf_of_le_left (le j)])).trans (img_inf_unit (P.mid.total _ j) (P.mid.total _ none ⊓ Y k))
      · convert (rθ 2 j).img (1 - x k) using 1
        exact img_img.trans (.trans (congrArg _ (by simp [eq, mul_sub, sub_mul])) img_img.symm))
    (by
      rintro (k | k | k) j
      · fin_cases k; exacts [lim_mono fun _ => inf_le_inf_left _ (Real.cond_mono _ le_top), lim_mono fun _ => inf_le_inf_left _ (Real.cond_mono _ le_top), le j]
      exacts [inf_le_inf_right _ (le j), img_mono (le j)])
    (fun k => le_trans (mul_le_mul_of_nonneg_left (by
      have : r ≤ (L + 1) * r := le_mul_of_one_le_left r0 (by simp)
      obtain k | k | k := k
      · fin_cases k; exacts [hx.1.trans this, hy.1.trans this, dim]
      exacts [(dim_mono inf_le_left).trans dim, Marked.realDim_map_le₂.trans dim]) (Nat.cast_nonneg _)) small) (T := fun k => T k.isRight {0, 1}) (fun _ => cT ..)
    (by rintro (k | k | k); exacts [⟨lf .., lθ _ _ _ (by decide)⟩, ⟨lies_pi.2 fun j => lies_inf ((lf 2 ..).apply j) (lY ..), lθ _ _ _ (by decide)⟩,
      ⟨lies_pi.2 fun j => lies_img ((lf 2 ..).apply j) (lq' k), lθ _ _ _ (by decide)⟩]) fun _ => dT _ _ 2 (by decide)
  simp only [show ∀ b, T b {0, 1} ∪ .range (piece 2 e) = T b {0, 1, 2} from fun _ => by rw [← zone_one, Set.union_assoc, zone_union]; rfl] at marks part
  choose a b eu ev using rational
  choose part lu lv com using part
  have lμ j := (marks j).2.mono (Set.iUnion_subset fun _ => up le_rfl)
  have own : T false {0, 1, 2} ⊆ P.sites ∪ .range e := Set.union_subset_union (Set.union_empty _).subset zone_subset
  have mem {k k' g} (o : Lies (P.sites ∪ .range e ∪ l) g) (h) : v k * g * u k' ∈ localRing (P.sites ∪ .range e ∪ l) fun j => 𝕌 ∙ γ.emb (μ j) :=
    ⟨(lying 𝕌 _).mul_mem (mul_mem ((lv k).mono (sT ..)) o) ((lu k').mono (sT ..)), (part k).keeps (part k') h⟩
  refine ⟨⟨_, P.countable.union (Set.countable_range e), Set.subset_union_left, μ, fun j => ⟨(marks j).1, (lμ j).mono (sT ..)⟩, (u <| .inl ·), (v <| .inl ·),
    fun k => b (.inl k) * a (.inl k), fun k => by simp [eu, ev, mul_assoc], ⟨fun _ m => .inl (.inl m), (part <| .inl ·), fun k => ⟨(lu _).mono (sT ..), (lv _).mono (sT ..)⟩,
      fun k j => (com _ j).1, piece 3 e, fun _ m => .inl (.inr (Set.range_comp_subset_range _ e m)), (piece 3 e).lies.apart (lies_prod.2 ⟨lies_pi.2 (γ.emb.lies_iff.2 <| lμ ·),
        lies_prod.2 ⟨lies_pi.2 fun _ => (lu _).mono (up le_rfl), lies_pi.2 fun _ => (lv _).mono (up le_rfl)⟩⟩) (dT _ _ 3 (by decide)).symm⟩,
    ⟨(lu (.inl 2)).mono own, (lv (.inl 2)).mono own, fun j => (com (.inl 2) j).2.mono own⟩,
    ((norm_le_realDim (Submodule.subtype _) ⟨_, (part (.inl 2)).top⟩).trans dim).trans_lt (by linarith),
    fun k => ⟨b (.inr (.inl k)) * a (.inl 2), _, _, part (.inr (.inl k)), (lu _).mono (sT ..), (lv _).mono (sT ..), by simp [eu, ev, mul_assoc]⟩,
    fun k => ⟨b (.inl 2) * (1 - x k) * a (.inr (.inr k)), ?_⟩⟩, dO⟩
  rw [show γ.emb (b (.inl 2) * (1 - x k) * a (.inr (.inr k))) = v (.inl 2) * (1 - q k) * u (.inr (.inr k)) by simp [eu, ev, eq, mul_assoc, mul_sub, sub_mul]]
  refine ⟨mem (Lies.mono (lq' k) (sT ..)) fun _ => le_rfl, by simp only [← mul_assoc, (part _).absorb], by rw [mul_assoc, orth Sum.inr_ne_inl, mul_zero],
    fun y m => by simp only [← mul_assoc, (part (.inl 2)).inv m.1]; rw [mul_one_sub, (pr k).mul m, sub_self, zero_mul], fun g m z => ?_⟩
  have fix : (1 - q k) * g = g := by rw [one_sub_mul, z _ (pr k).mem.2, sub_zero]
  refine ⟨_, mem (k := .inr (.inr k)) (k' := .inl 2) m.1 fun j => img_img.trans_le (fix.symm ▸ mem_keeping.1 (m.2 j)), ?_, by simp only [← mul_assoc, orth Sum.inl_ne_inr, zero_mul], ?_⟩
  · obtain ⟨y, t, e⟩ := mem_img.1 (part (.inr (.inr k))).top
    rw [← mul_assoc, ← e, mul_assoc y, fix, (part (.inl 2)).inv (m.2 none y t)]
  · rw [← mul_assoc, ← mul_assoc, (part (.inr (.inr k))).inv (mul_mem_img (part (.inl 2)).top), mul_assoc (v _), fix]
end GaussianVarieties.Descent
