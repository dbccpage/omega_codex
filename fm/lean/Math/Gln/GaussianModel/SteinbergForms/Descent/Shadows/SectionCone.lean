import Gln.GaussianModel.SteinbergForms.Descent.Shadows.Section
import Gln.GaussianModel.SteinbergForms.Descent.Angles.FormLimits

noncomputable section
namespace SteinbergForms.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Real Finset Filter Topology Weight Shadow Function

variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {I I' : Type} [DecidableEq I] [DecidableEq I'] {w' : Weight I} {G : Cx Ω (Finset I)} {Z : Set Site} {ε : ℝ}
  {S₀ : Finset I} {C : CoinSiteAssignment Ω I} {k : I} {x : Ω.Sub Unit}

def Weight.one (R : Finset I) : Weight I := fun S => (if S ⊆ R then 1 else 0, -(π * #(R \ S)))

theorem Weight.one_eq (R : Finset I) : Weight.one R = (Angle.Form.delta R).weight := by
  ext S <;> simp [Weight.one, Angle.Form.weight, sum_ite, ← sdiff_eq_filter, mul_comm]

theorem Weight.stable_one (R : Finset I) : (Weight.one R).IsStable := one_eq R ▸ Angle.stable_delta R

namespace CoinSiteAssignment

theorem isIn_arrow (d : Disjoint Z C.all) (o : On (C.sites k ∪ Z) x) (g : G.In C.cls) : (G.arrow k x).cone.In (C.drop {k}).cls := by
  have a S : (C.drop {k}).cls S x := C.cls_drop.2 fun l m =>
    have := C.pairwise (notMem_singleton.1 m); ⟨C.fits_of_off (by sites [C.subset_all l]), fun _ => by sites [C.subset_all l]⟩
  have b n (S : Finset I) : (C.drop {k}).cls S (G.sub n (S.erase k)) := C.cls_le_drop _ _ (C.cls_mono (S.erase_subset k) (g n _))
  have c n S : (C.drop {k}).cls S (G.sub n (insert k S)) := C.cls_drop.2 fun l m => (C.cls_iff.1 (g n (insert k S)) l).imp_right (by grind)
  exact .cone (A := (tails G k).cut x) (E := heads G k) (fun n S => Class.inf _ (b n S) (Class.pow _ (a S))) c _

variable [Fintype I] [Complete Ω] [IsRich Ω]

theorem rank_arrow (c : Z.Countable) (d : Disjoint Z C.all) (o : On (C.sites k ∪ Z) x) (r : rk x = C.μ k) (s : w'.IsStable)
    (z : ∀ S, k ∈ S → (w' S).1 = 0) (g : G.In (C.within (On Zᶜ))) (θ) :
    C.μ k * C.rank ((Weight.one {k}).mul w' {k}) θ G ≤ (C.drop {k}).rank w' θ (G.arrow k x).cone ∧
      (Generic (C.sites k) (C.spare k) Z (C.swap k) x ε → (C.drop {k}).rank w' θ (G.arrow k x).cone ≤
        C.μ k * C.rank ((Weight.one {k}).mul w' {k}) θ G + ε * (C.rank w' θ G + C.rank w' (θ + π) G)) := by
  have cls : G.In C.cls := fun n S => (g n S).1
  have pos := C.μ_pos k
  obtain ⟨R, cR, off⟩ := exists_sites G
  obtain ⟨R', cR', off'⟩ := exists_sites (G.arrow k x).cone
  choose D nice fresh using exists_nice (J := {k}ᶜ) (S₀ := ∅) C s θ (by simp) (by simpa [sdiff_eq_empty_iff_subset, -sdiff_compl] using z)
    ((cR.union cR').union (c.union C.countable_all))
  have bound (w : Weight I) : ∃ M, ∀ (_ : ℕ) S, (w S).1 ≤ M := (Finite.exists_le fun S => (w S).1).imp fun _ h _ => h
  have h : Steady C w' θ D 1 {k}ᶜ 0 ∅ := approx_of_nice nice tendsto_id (fun _ => rfl) (fun _ => s) (bound _) (by simp)
  have sound i := (nice i).sound
  choose Q y cQ new ry gen using fun i => exists_generic (Fin ((D i).v k + 1)) (C.countable k) (C.disjoint k) (C.packing k) (C.on_swap k)
    ((cR.union (sound i).countable).union C.countable_all) pos (C.μ_le k) (i.one_div_pos_of_nat (α := ℝ))
  simp only [Set.disjoint_union_right] at fresh new
  let E i : Datum Ω I I := ⟨(D i).K, update (D i).s k (.line k _ (y i)), (D i).v, update (D i).Q k (Q i), (D i).Z ∪ Q i, max (D i).ε (1 / (i + 1))⟩
  have test i : (E i).test {k}ᶜ = (D i).test {k}ᶜ := Kernel.test_congr _ fun l m => update_of_ne (by simpa using m) ..
  have sk i : (E i).s k = .line k _ (y i) := update_self ..
  have h₁ : Steady (C.drop {k}) w' θ D 1 {k}ᶜ 0 ∅ := ⟨fun _ => rfl, h.stable, h.bounded, ⟨id, fun i => { sound i with
    generic l m := by simpa only [drop_sites, drop_spare, drop_swap, mem_compl.1 m, ite_false] using (sound i).generic l m
    apart l m := by simpa only [drop_sites, drop_spare, mem_compl.1 m, ite_false] using (sound i).apart l m }⟩, h.natural, h.window, h.disjoint, h.table⟩
  have h₂ : Steady C ((Weight.one {k}).mul w' {k}) θ E (.mk (C.μ k)⁻¹ (by positivity) * (1 : ℕ → NNReal) ·) (insert k {k}ᶜ) 0 ∅ := by
    refine ⟨h.μ_eq, fun _ => (stable_one _).mul _ s, bound _, ⟨id, fun i => ?_⟩, Natural.mul (D := E) ⟨h.natural.large,
      by simpa only [max_self] using h.natural.small.max tendsto_one_div_add_atTop_nhds_zero_nat, h.natural.exact, h.natural.pure⟩ _, h.window, by simp, fun S => ?_⟩
    · obtain ⟨coins, countable, oK, form, rank, generic, apart, subset, off, pairwise⟩ := sound i
      have all {p : I → Form Ω I → Set Site → Prop} (a : p k (.line k _ (y i)) (Q i)) (b : ∀ l ∈ ({k}ᶜ : Finset I), p l ((D i).s l) ((D i).Q l)) :
          ∀ l ∈ insert k ({k}ᶜ : Finset I), p l ((E i).s l) ((E i).Q l) := fun l _ => by
        obtain rfl | n := eq_or_ne l k
        exacts [by simpa [E] using a, by simpa [E, n] using b l]
      have q l : Disjoint (Q i) (C.sites l ∪ C.spare l) := (new i).2.mono_right (C.subset_all l)
      refine ⟨coins, countable.union (cQ i), On.inl oK, all (p := fun l s _ => ∃ g, s = .line l ((D i).v l) g) ⟨_, rfl⟩ form,
        all (p := fun l s _ => rk s.sub = C.μ l) (ry i) rank,
        all (p := fun l s Q => Generic (C.sites l) (C.spare l) Q (C.swap l) s.sub (E i).ε) ((gen i).mono (le_max_right ..))
          fun l m => (generic l m).mono (le_max_left ..), fun l _ => .union_left ((fresh i).2.2.mono_right (C.subset_all l)) (q l),
        all (p := fun _ _ Q => Q ⊆ (E i).Z) Set.subset_union_right fun l m => (subset l m).trans Set.subset_union_left,
        all (p := fun _ _ Q => On Qᶜ (D i).K.sub) (On.compl oK (new i).1.2) off, ?_⟩
      rw [coe_insert]
      refine .insert (pairwise.mono_on fun l m => (update_of_ne (by simpa using m) ..).le) fun l m n => ?_
      simpa [E, n.symm] using (new i).1.2.mono_right (subset l m)
    have same i j S₀ n (e : ∀ l ≠ k, j l = 0) : (E i).table {k}ᶜ j S₀ S n = if S \ {k}ᶜ = S₀ then (D i).table {k}ᶜ 0 ∅ (S \ {k}) n else 0 := by
      have u l (m : l ∈ {k}ᶜ \ S) : (E i).s l = (D i).s l := update_of_ne (by simpa using (mem_sdiff.1 m).1) ..
      rw [Datum.table, Datum.table, ite_eq_left (c := (S \ {k}) \ {k}ᶜ = ∅) (by simp), show {k}ᶜ \ (S \ {k}) = {k}ᶜ \ S by ext; simp; tauto,
        prod_congr rfl fun l m => congrArg (rk ·.sub) (u l m), sum_congr rfl fun l m => congrArg Form.width (u l m)]
      simp only [Kernel.h, Cx.h, Cx.cycles, Cx.bounds, E, (nice i).only.box (j := j - ∑ l ∈ {k}ᶜ \ S, ((D i).s l).width)
        (j' := 0 - ∑ l ∈ {k}ᶜ \ S, ((D i).s l).width) fun l m => by simp [e l (by simpa using m)]]
    simp only [Datum.table_insert _ (by simp : k ∉ ({k}ᶜ : Finset I)) (notMem_empty k)]
    by_cases m : k ∈ S
    · refine ((h.table (S \ {k})).mul (C.μ k)⁻¹).congr fun i n => ?_
      rw [ite_eq_left m, Pi.zero_apply, same _ 0 _ _ fun _ _ => rfl]
      simp [table, Weight.mul, Weight.one, m, unit, prod_eq_mul_prod_sdiff_singleton_of_mem m]; ring
    · refine ((h.table S).shift 1).congr fun i n => ?_
      rw [ite_eq_right m, sk, same _ _ _ _ (by simp +contextual)]
      simp [table, Weight.mul, Weight.one, m, ry, pos.ne', sdiff_singleton_eq_erase]; ring_nf
  have o₂ i := off (Set.disjoint_union_left.2 ⟨(fresh i).1.1, (new i).1.1⟩)
  have t := (h.tendsto cls (fun i => off (fresh i).1.1) 0).add (h.tendsto cls (fun i => off (fresh i).1.1) (0 + 1))
  have t₁ := h₁.tendsto (isIn_arrow d o cls) (fun i => off' (fresh i).1.2) 0
  have t₂ := (h₂.tendsto cls o₂ 0).const_mul (C.μ k)
  simp only [Pi.one_apply, NNReal.coe_one, one_mul, mul_one, NNReal.coe_mk, mul_inv_cancel_left₀ pos.ne', zero_add, Int.cast_zero, Int.cast_one, zero_mul,
    add_zero] at t t₁ t₂
  suffices key : ∀ i : ℕ, letI a := (D i).h {k}ᶜ 0 ∅ 0 (G.arrow k x).cone; letI b := (E i).h (insert k {k}ᶜ) 0 ∅ 0 G
      letI c := (D i).h {k}ᶜ 0 ∅ 0 G + (D i).h {k}ᶜ 0 ∅ 1 G
      b ≤ a + 1 / (i + 1) * c ∧ (Generic (C.sites k) (C.spare k) Z (C.swap k) x ε → a ≤ b + ε * c) from
    ⟨(le_of_tendsto_of_tendsto' t₂ (t₁.add (tendsto_one_div_add_atTop_nhds_zero_nat.mul t)) fun i => (key i).1).trans (by simp),
      fun g => le_of_tendsto_of_tendsto' t₁ (t₂.add (t.const_mul ε)) fun i => (key i).2 g⟩
  intro i
  have coins : k ∉ ((D i).test {k}ᶜ).coins := by simp [(sound i).test_coins]
  have oK : On (C.sites k ∪ C.spare k ∪ (Q i ∪ Z))ᶜ ((D i).test {k}ᶜ).sub := by
    obtain ⟨-, _, _⟩ := fresh i; obtain ⟨⟨-, _⟩, _⟩ := new i; have := C.subset_all k
    refine test_mem (by sites [(sound i).on_kernel]) _ fun l m => ?_
    rw [mem_toList] at m
    sites [((sound i).generic l m).on_sites, (sound i).subset l m, C.subset_all l, C.pairwise (notMem_singleton.1 (mem_compl.1 m))]
  have a j n S : C.fits k ((value ((D i).test {k}ᶜ) G).sub j n S) ∧ On (Q i ∪ Z)ᶜ ((value ((D i).test {k}ᶜ) G).sub j n S) :=
    ⟨value_mem (C.fits_of_off (by sites)) (fun n _ _ => (C.cls_iff.1 (cls n _) k).1) j n,
      value_mem (by sites) (fun n _ _ => Set.compl_union .. ▸ On.inter (off (new i).1.1 n _) (g n _).2) j n⟩
  have b : ∀ j n, On (C.sites k ∪ C.spare k)ᶜ ((value ((D i).test {k}ᶜ) G).sub j n ∅) :=
    value_mem (by sites) fun n _ l => off_of_cls (cls n _) (by simpa using mt (@l k) coins)
  have line := constantOn_value_line (G := G) (K := (D i).test {k}ᶜ) (l := k) ((nice i).only.test _ _) (by simp) _ (y i)
  have ix j n : Indep ((value ((D i).test {k}ᶜ) G).sub j n ∅) x := by sites [(a j n ∅).2, b j n]
  have iy j n : Indep ((value ((D i).test {k}ᶜ) G).sub j n ∅) (y i) := by sites [(a j n ∅).2, b j n, (gen i).on_sites]
  have e : ((value ((E i).test (insert k {k}ᶜ)) G).twist 0).h = ((value (((E i).test {k}ᶜ).cone ((E i).s k) {k}) G).twist 0).h :=
    (((E i).test_insert (by simp)).some.act G).h_eq 0
  unfold Datum.h
  rw [e, test, sk, h_coin _ _ coins, h_value_arrow coins (notMem_empty k) (ix 0), h_arrow _ _ (notMem_empty k) (iy _), h_arrow _ _ (notMem_empty k) (ix _),
    line.h_eq, constantOn_plain.h_eq, ry, r, zero_add]
  constructor
  · have := line.rank_le constantOn_plain (r.trans (ry i).symm) (gen i) o (cQ i) c ((new i).2.mono_right (C.subset_all k)) a b
    linarith [this 0, this 1]
  · intro g
    have := constantOn_plain.rank_le line ((ry i).trans r.symm) g (gen i).on_sites c (cQ i) (d.mono_right (C.subset_all k)) (Set.union_comm .. ▸ a) b
    linarith [this 0, this 1]

theorem rank_one_le {l : List I} {x : I → Ω.Sub Unit} {Q : I → Set Site} (d : l.Nodup) (m : ∀ k ∈ l, k ∉ S₀) (r : ∀ k ∈ l, rk (x k) = C.μ k)
    (o : ∀ k ∈ l, On (C.sites k ∪ Q k) (x k)) (q : ∀ k, Disjoint (Q k) C.all) (q' : Pairwise fun k l => Disjoint (Q k) (Q l))
    (g : G.In C.cls) (g' : ∀ k ∈ l, G.In fun _ => On (Q k)ᶜ) (n : ℤ) :
    C.rank ((Weight.one l.toFinset).mul (single S₀) l.toFinset) (n * π - π / 2) G ≤ (G.koszul x l).h n S₀ / C.unit (l.toFinset ∪ S₀) := by
  induction l using List.reverseRecOn generalizing C G with
  | nil =>
    have e : (Weight.one ∅).mul (single S₀) ∅ = single S₀ := by ext <;> simp [Weight.one, Weight.mul]
    rw [List.toFinset_nil, e, rank_corner (.single S₀) g (S₀ := S₀) (by simp [single]), split, Fintype.sum_eq_single S₀ (by simp +contextual [table, single]),
      sum_eq_single n _ fun h => by simp [h_eq_zero h]]
    · simp [table, single, bump, Cx.koszul, pi_pos, pi_pos.le, div_eq_mul_inv (G.h n S₀), le_div_iff₀]
    intro i _ ne
    rw [table, bump_eq_zero, mul_zero, zero_div, mul_zero]
    refine (by exact_mod_cast (by omega : i + 1 ≤ n ∨ n + 1 ≤ i) : (i + 1 : ℝ) ≤ n ∨ (n + 1 : ℝ) ≤ i).imp ?_ ?_ <;> intro <;> simp only [single] <;>
      nlinarith [pi_pos]
  | append_singleton l k ih =>
    obtain ⟨new, d⟩ := List.nodup_cons.1 (List.nodup_append_comm.1 d)
    simp only [List.forall_mem_append, List.forall_mem_singleton] at m r o g'
    obtain ⟨Z, z, c, u⟩ := On.exists_countable o.2
    have ne {i} (h : i ∈ l) : i ≠ k := ne_of_mem_of_not_mem h new
    have a := (rank_arrow (G := G) (Z := Z ∩ Q k) (ε := 0) (c.mono Set.inter_subset_left) ((q k).mono_left Set.inter_subset_right) (by sites) r.2
      ((stable_one l.toFinset).mul l.toFinset (.single S₀)) (fun S h => mul_eq_zero_of_right _ (ite_eq_right (ne_of_mem_of_not_mem' (by simpa [h] using new) m.2)))
      (fun n S => ⟨g n S, On.mono (g'.2 n S) (by simp)⟩) (n * π - π / 2)).1
    have b := ih (C := C.drop {k}) d m.1 r.1 (fun i h => by simpa [ne h] using o.1 i h)
      (fun i => (q i).mono_right (Set.iUnion_mono fun j => by by_cases e : j = k <;> simp [e])) (isIn_arrow (q k) o.2 g)
      fun i h =>
        have : On (Q i)ᶜ (x k) := by sites [o.2, q i, q' (ne h), C.subset_all k]
        .cone (A := (tails G k).cut (x k)) (E := heads G k) (fun n S => Class.inf _ (g'.1 i h n (S.erase k)) (Class.pow _ this)) (fun n S => g'.1 i h n (insert k S)) _
    have e : (l ++ [k]).toFinset = insert k l.toFinset := by simp
    replace new : k ∉ l.toFinset := by simpa using new
    rw [e, insert_union, unit, prod_insert (notMem_union.2 ⟨new, m.2⟩), mul_comm (C.μ k), ← div_div, le_div_iff₀' (C.μ_pos k), Cx.koszul, List.foldr_append]
    refine le_of_eq_of_le ?_ (a.trans b)
    generalize l.toFinset = J at new
    congr 2; ext S : 1
    have x : S \ {k} ∩ J = S ∩ J := by grind
    have y : S \ insert k J = (S \ {k}) \ J := by grind
    simp only [Weight.mul, Weight.one, x, y, inter_subset_right, ite_true, one_mul, sdiff_inter_self_right, Prod.mk.injEq, true_and]
    by_cases s : k ∈ S
    · simp [insert_sdiff_of_mem _ s, sdiff_eq_empty_iff_subset.2 (singleton_subset_iff.2 s)]
    · simp [insert_sdiff_of_notMem _ s, new, sdiff_eq_left.2 (disjoint_singleton_left.2 s)]; ring

structure IsGeneral (C : CoinSiteAssignment Ω I) (k : I) (x : Ω.Sub Unit) (Z : Set Site) (ε : ℝ) : Prop extends Generic (C.sites k) (C.spare k) Z (C.swap k) x ε where
  countable : Z.Countable
  disjoint : Disjoint Z C.all
  rk_eq : rk x = C.μ k

variable (C) in
theorem exists_isGeneral (k : I) {R : Set Site} (r : R.Countable) (e : 0 < ε) : ∃ x Z, Disjoint Z R ∧ C.IsGeneral k x Z ε := by
  obtain ⟨Z, x, c, d, r, g⟩ := exists_generic Unit (C.countable k) (C.disjoint k) (C.packing k) (C.on_swap k) (r.union C.countable_all) (C.μ_pos k) (C.μ_le k) e
  rw [Set.disjoint_union_right] at d
  exact ⟨x, Z, d.1, g, c, d.2, r⟩

namespace IsGeneral
variable (h : C.IsGeneral k x Z ε)
include h

theorem map (e : SitedFieldEmbedding Ω Ω') : (C.map e).IsGeneral k (e x) Z ε := ⟨h.toGeneric.map e, h.countable, h.disjoint, (e.rk_eq x).trans h.rk_eq⟩

theorem copy (σ : Equiv.Perm Site) : (C.copy σ).IsGeneral k (perm σ x) (σ '' Z) ε := ⟨h.toGeneric.copy σ, h.countable.image σ, by
  simpa only [all, copy_sites, copy_spare, ← Set.image_union, ← Set.image_iUnion, Set.disjoint_image_iff σ.injective] using h.disjoint, by simp [h.rk_eq]⟩

theorem congr {C' : CoinSiteAssignment Ω I'} {k'} (d : Disjoint Z C'.all)
    (e : C.sites k = C'.sites k' ∧ C.spare k = C'.spare k' ∧ C.swap k = C'.swap k' ∧ C.μ k = C'.μ k') : C'.IsGeneral k' x Z ε :=
  ⟨by simpa only [e] using h.toGeneric, h.countable, d, h.rk_eq.trans e.2.2.2⟩

theorem isIn (g : G.In C.cls) : (G.arrow k x).cone.In (C.drop {k}).cls := isIn_arrow h.disjoint h.on_sites g

theorem rank_cone (s : w'.IsStable) (z : ∀ S, k ∈ S → (w' S).1 = 0) (g : G.In (C.within (On Zᶜ))) (θ) :
    (C.drop {k}).rank w' θ (G.arrow k x).cone ≤
      C.μ k * C.rank ((Weight.one {k}).mul w' {k}) θ G + ε * (C.rank w' θ G + C.rank w' (θ + π) G) :=
  (rank_arrow h.countable h.disjoint h.on_sites h.rk_eq s z g θ).2 h.toGeneric

end IsGeneral
end CoinSiteAssignment
end SteinbergForms.Descent
