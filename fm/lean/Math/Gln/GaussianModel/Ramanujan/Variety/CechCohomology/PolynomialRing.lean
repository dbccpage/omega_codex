import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.EulerCharacteristic

noncomputable section
namespace RamanujanBound.Variety.Shift
open Function Finset CategoryTheory
variable {k : Type} [CommRing k] {X : Variety k}

theorem good_of_regular {M : X.Mod} {R : Set X.G} {S : Set X.Form} {t : X.Form} (ht : t ∈ Submonoid.closure S) (irr : t.val ∈ X.irr)
    (h : ∀ s ∈ S, ∃ (P : X.Mod) (q : M.twist s.deg ⟶ P), Injective (M.mul s).hom ∧ Exact (M.mul s).hom q.hom ∧ Surjective q.hom ∧
      ∀ g ∈ R, s.deg + g ∈ R ∧ P.Good g) {g : X.G} (hg : g ∈ R) : M.Good g := by
  have key (t) (ht : t ∈ Submonoid.closure S) : ∀ g ∈ R, t.deg + g ∈ R ∧ (∀ m : M, t.val • m = 0 → m = 0) ∧
      (∀ c ∈ (M.H 0).deg g, (∃ m, X.toH M m = t.val • c) → ∃ m, X.toH M m = c) ∧ ∀ i, ∀ c ∈ (M.H (i + 1)).deg g, t.val • c = 0 → c = 0 := by
    induction ht using Submonoid.closure_induction with
    | one => simp
    | mul s t _ _ hs ht =>
      intro g hg
      obtain ⟨r, a, b, c⟩ := ht g hg
      obtain ⟨r', a', b', c'⟩ := hs _ r
      simp only [Form.val_mul, mul_smul, Form.deg_mul, add_assoc]
      exact ⟨r', fun m z => a m (a' _ z), fun x hx e => b x hx (b' _ ((M.H 0).smul_mem t.mem hx) e),
        fun i x hx z => c i x hx (c' i _ ((M.H _).smul_mem t.mem hx) z)⟩
    | mem s hs =>
      intro g hg
      obtain ⟨P, q, inj, ex, surj, h⟩ := h s hs
      obtain ⟨r, G⟩ := h g hg
      have E := ShortExact.of_exact inj ex surj
      have sm (i c) : X.mapH i (M.mul s).hom c = s.val • c := mapH_lsmul ..
      refine ⟨r, (injective_iff_map_eq_zero _).1 inj, fun c hc e => ?_, fun i c hc z => ?_⟩
      · rw [← sm] at e
        obtain ⟨m, hm, (e : X.toH _ m = X.mapH 0 (M.mul s).hom c)⟩ :=
          Mod.exists_preimage (M.twist s.deg).toH ((Mod.mapH (M.mul s) 0).map_mem hc) e
        obtain ⟨m, rfl⟩ := (ex m).1 (G.eq_zero (q.map_mem hm) (toH_eq_zero.1 (by rw [← mapH_toH, e, (E.exact₂ 0).apply_apply_eq_zero])))
        exact ⟨m, E.injective ((mapH_toH _ m).trans e)⟩
      · obtain ⟨b, hb, rfl⟩ := E.exists₁ hc ((sm _ c).trans z)
        obtain _ | i := i
        · obtain ⟨m, -, rfl⟩ := G.exists hb
          obtain ⟨m, rfl⟩ := surj m
          exact (E.exact₃ 0 _).2 ⟨_, mapH_toH _ m⟩
        · rw [show b = 0 from (G.higher i).le hb, map_zero]
  have key (n : ℕ) := (key _ (_root_.pow_mem ht n) g hg).2
  refine .of (fun m _ z => (z _ irr).elim fun n => (key n).1 m)
    (fun c hc => (exists_toH_eq_pow_smul (Ideal.le_radical irr) c).elim fun n => (key n).2.1 c hc) fun i => eq_bot_iff.2 fun c hc => ?_
  exact (X.null_H M i c _ irr).elim fun n => (key n).2.2 i c hc

theorem H_ne_bot_of_regular {M P : X.Mod} {s : X.Form} (q : M.twist s.deg ⟶ P.twist s.deg) (inj : Injective (M.mul s).hom)
    (ex : Exact (M.mul s).hom q.hom) (surj : Surjective q.hom) {i : ℕ} {g : X.G} (z : (M.H i).deg (g + s.deg) = ⊥) (h : (M.H i).deg g ≠ ⊥) :
    ∃ n, i = n + 1 ∧ (P.H n).deg (g + s.deg) ≠ ⊥ := by
  have E := ShortExact.of_exact inj ex surj
  obtain _ | i := i
  · exact (h (E.bot₀ ((M.cohomologyDegreePart_twist ..).trans z))).elim
  · exact ⟨i, rfl, fun z' => h (E.bot₁ ((P.cohomologyDegreePart_twist ..).trans z') ((M.cohomologyDegreePart_twist ..).trans z))⟩

variable {σ ι : Type} [Fintype ι] [DecidableEq ι] {b : σ → ι}

variable (X b) in
structure Variables where
  d : (ι → ℤ) →+ X.G
  x : σ → X.A
  mem (s) : x s ∈ X.deg (d (Pi.single (b s) 1))
  regular {T s a} : s ∉ T → x s * a ∈ Ideal.span (x '' T) → a ∈ Ideal.span (x '' T)
  irr : X.irr = ∏ j, Ideal.span (x '' (b ⁻¹' {j}))
  mem_span {g j a} : a ∈ X.deg (d g) → g j ≠ 0 → a ∈ Ideal.span (x '' (b ⁻¹' {j}))
  neg {g j} : g j < 0 → X.deg (d g) = ⊥
  zero : X.deg 0 ≤ k ∙ 1
  one_notMem [Nontrivial k] (T) : 1 ∉ Ideal.span (x '' T)

variable (b) in
def count (U : Finset σ) (j : ι) : ℕ := #{s ∈ U | b s = j}

variable {U : Finset σ} {s : σ} {j : ι} {g : ι → ℤ} {i : ℕ}

omit [Fintype ι] in
theorem count_pos : 0 < count b U j ↔ ∃ s ∈ U, b s = j := by simp [count, Finset.Nonempty]

omit [Fintype ι] in
theorem count_erase [DecidableEq σ] (h : s ∈ U) (j : ι) : count b U j = count b (U.erase s) j + if j = b s then 1 else 0 := by
  simp only [count, card_filter, ← sum_erase_add _ _ h, eq_comm (a := j)]

namespace Variables
variable (V : Variables X b)

instance (T : Set σ) : X.Homog (.span (V.x '' T)) := X.homog_span (Set.forall_mem_image.2 fun s _ => ⟨_, V.mem s⟩)

abbrev Q (U : Finset σ) : X.Mod := X.O.quot (Ideal.span (V.x '' {s | s ∉ U}))

abbrev form (s : σ) : X.Form := ⟨_, _, V.mem s⟩

theorem exact [DecidableEq σ] (h : s ∈ U) : ∃ q : (V.Q U).twist (V.form s).deg ⟶ (V.Q (U.erase s)).twist (V.form s).deg,
    Injective ((V.Q U).mul (V.form s)).hom ∧ Exact ((V.Q U).mul (V.form s)).hom q.hom ∧ Surjective q.hom := by
  have e : V.x '' {t | t ∉ U.erase s} = insert (V.x s) (V.x '' {t | t ∉ U}) := by
    rw [← Set.image_insert_eq]; congr 1; ext; simp; tauto
  refine ⟨Mod.twistMap (Mod.quotMap (𝟙 X.O) _ _ (Ideal.span_mono (e ▸ Set.subset_insert _ _))) _, (injective_iff_map_eq_zero _).2 ?_, ?_, ?_⟩
  · rintro ⟨a⟩ z
    exact (Submodule.Quotient.mk_eq_zero _).2 (V.regular (s := s) (not_not.2 h) ((Submodule.Quotient.mk_eq_zero _).1 z))
  · rintro ⟨a⟩
    refine (Submodule.Quotient.mk_eq_zero (x := a) _).trans ?_
    rw [e, Ideal.mem_span_insert]
    constructor
    · rintro ⟨c, z, hz, rfl⟩
      exact ⟨Submodule.Quotient.mk c, (Submodule.Quotient.eq _ (x := V.x s * c)).2 (by simpa [mul_comm] using hz)⟩
    · rintro ⟨⟨c⟩, e⟩
      exact ⟨c, _, (Submodule.Quotient.eq _ (y := V.x s * c)).1 e.symm, by ring⟩
  · rintro ⟨a⟩
    exact ⟨Submodule.Quotient.mk a, rfl⟩

theorem block_le (h : ¬ 0 < count b U j) : Ideal.span (V.x '' (b ⁻¹' {j})) ≤ .span (V.x '' {s | s ∉ U}) :=
  Ideal.span_mono (Set.image_mono fun s e m => h (count_pos.2 ⟨s, m, e⟩))

theorem null (h : ¬ 0 < count b U j) : X.Null (V.Q U) :=
  null_quotient.2 fun m _ ha => ⟨1, Ideal.mul_mem_right m _ <| by
    rw [pow_one]; exact V.block_le h ((V.irr.le.trans (Ideal.prod_le_inf.trans (inf_le (mem_univ j)))) ha)⟩

theorem good_Q (h : ∀ j, -(count b U j : ℤ) < g j) : (V.Q U).Good (V.d g) := by
  classical
  induction U using Finset.strongInduction generalizing g with | _ U ih =>
  by_cases! c : ∀ j, 0 < count b U j
  · choose s hs e using fun j => count_pos.1 (c j)
    refine good_of_regular (R := V.d '' {g | ∀ j, -(count b U j : ℤ) < g j}) (S := V.form '' U) (t := ∏ j, V.form (s j))
      (prod_mem fun j _ => Submonoid.subset_closure ⟨_, hs j, rfl⟩) ?_ ?_ ⟨g, h, rfl⟩
    · rw [Form.val_prod, V.irr]
      exact Ideal.prod_mem_prod fun j _ => Ideal.subset_span ⟨_, e j, rfl⟩
    · rintro _ ⟨s, hs, rfl⟩
      obtain ⟨q, inj, ex, surj⟩ := V.exact hs
      refine ⟨_, q, inj, ex, surj, ?_⟩
      rintro _ ⟨g, hg, rfl⟩
      have := fun j => And.intro (hg j) (count_erase (b := b) hs j)
      refine ⟨⟨_, fun j => ?_, map_add ..⟩, Mod.good_twist.2 (map_add V.d .. ▸ ih _ (erase_ssubset hs) fun j => ?_)⟩ <;>
        specialize this j <;> simp only [Pi.add_apply, Pi.single_apply] <;> split_ifs at this ⊢ <;> omega
  · obtain ⟨j, c⟩ := c
    rw [Mod.good_of_null (V.null c.not_gt), eq_bot_iff]
    rintro _ ⟨a, ha, rfl⟩
    exact (Submodule.Quotient.mk_eq_zero _).2 (V.block_le c.not_gt (V.mem_span ha (by have := h j; omega)))

theorem H_step [DecidableEq σ] (hs : s ∈ U) (z : ((V.Q U).H i).deg (V.d (g + Pi.single (b s) 1)) = ⊥) (h : ((V.Q U).H i).deg (V.d g) ≠ ⊥) :
    ∃ n, i = n + 1 ∧ ((V.Q (U.erase s)).H n).deg (V.d (g + Pi.single (b s) 1)) ≠ ⊥ := by
  obtain ⟨q, inj, ex, surj⟩ := V.exact hs
  rw [map_add] at z ⊢
  exact H_ne_bot_of_regular (M := V.Q U) (P := V.Q (U.erase s)) (s := V.form s) q inj ex surj z h

theorem H_Q (h : ((V.Q U).H i).deg (V.d g) ≠ ⊥) :
    ∃ n : ι → ℕ, i = ∑ j, n j ∧ ∀ j, 0 < count b U j ∧ (n j = 0 ∧ 0 ≤ g j ∨ n j + 1 = count b U j ∧ g j ≤ -(count b U j : ℤ)) := by
  classical
  induction U using Finset.strongInduction generalizing g i with | _ U ih =>
  have c (j) : 0 < count b U j := by_contra fun c => h (eq_bot_iff.2 fun x _ => (V.null c).H_eq_zero x)
  induction g using (measure fun g : ι → ℤ => ∑ j, (-g j).toNat).wf.induction with | _ g ih' =>
  by_cases! hg : ∀ j, -(count b U j : ℤ) < g j
  · obtain _ | i := i
    · refine ⟨0, by simp, fun j => ⟨c j, .inl ⟨rfl, not_lt.1 fun n => h (eq_bot_iff.2 fun x hx => ?_)⟩⟩⟩
      obtain ⟨_, ⟨a, ha, rfl⟩, rfl⟩ := (V.good_Q hg).exists hx
      rw [show a = 0 from (V.neg n).le ha, map_zero, map_zero]; rfl
    · exact (h ((V.good_Q hg).higher i)).elim
  obtain ⟨j, hg⟩ := hg
  obtain ⟨s, hs, rfl⟩ := count_pos.1 (c j)
  have cs := c (b s)
  by_cases z : ((V.Q U).H i).deg (V.d (g + Pi.single (b s) 1)) = ⊥
  · obtain ⟨i, rfl, z'⟩ := V.H_step hs z h
    obtain ⟨n, rfl, hn⟩ := ih _ (erase_ssubset hs) z'
    refine ⟨n + Pi.single (b s) 1, by simp [sum_add_distrib], fun j => ?_⟩
    have := And.intro (hn j) (count_erase (b := b) hs j)
    simp only [Pi.add_apply, Pi.single_apply] at this ⊢
    split_ifs at this ⊢ <;> subst_vars <;> omega
  · have lt : ∑ j, (-(g + Pi.single (b s) 1 : ι → ℤ) j).toNat < ∑ j, (-g j).toNat :=
      sum_lt_sum (fun j _ => by simp only [Pi.add_apply, Pi.single_apply]; split_ifs <;> omega)
        ⟨b s, mem_univ _, by simp only [Pi.add_apply, Pi.single_eq_same]; omega⟩
    refine (ih' _ lt z).imp fun n hn => ⟨hn.1, fun j => ?_⟩
    have := hn.2 j
    simp only [Pi.add_apply, Pi.single_apply] at this
    split_ifs at this <;> subst_vars <;> omega

variable [Fintype σ]

theorem bijective : Bijective (X.O.toQuot (Ideal.span (V.x '' {s | s ∉ univ}))).hom :=
  ⟨LinearMap.ker_eq_bot.1 ((Submodule.ker_mkQ _).trans (by simp)), Submodule.mkQ_surjective _⟩

def equiv (i : ℕ) (g : X.G) : (X.O.H i).deg g ≃ₗ[k] ((V.Q univ).H i).deg g :=
  Mod.partEquiv ((Mod.functorH X i).mapIso (Mod.isoOfBijective _ V.bijective)) g

omit [Fintype ι] in
theorem count_univ : count b univ j = Nat.card (b ⁻¹' {j}) := (Nat.subtype_card _ (by simp)).symm

theorem good (h : ∀ j, -(Nat.card (b ⁻¹' {j}) : ℤ) < g j) : X.O.Good (V.d g) :=
  (Mod.good_congr _ V.bijective).2 (V.good_Q (by simpa only [count_univ]))

theorem H_ne_bot (h : (X.O.H i).deg (V.d g) ≠ ⊥) : (∀ j, 0 < Nat.card (b ⁻¹' {j})) ∧
    (∀ j, 0 ≤ g j ∨ g j ≤ -(Nat.card (b ⁻¹' {j}) : ℤ)) ∧ i = ∑ j with g j < 0, (Nat.card (b ⁻¹' {j}) - 1) := by
  rw [Ne, ← Submodule.subsingleton_iff_eq_bot, (V.equiv i _).toEquiv.subsingleton_congr, Submodule.subsingleton_iff_eq_bot] at h
  obtain ⟨n, rfl, hn⟩ := V.H_Q h
  simp only [count_univ, sum_filter] at hn ⊢
  refine ⟨fun j => (hn j).1, fun j => ?_, sum_congr rfl fun j _ => ?_⟩ <;> specialize hn j
  · omega
  · split_ifs <;> omega

def chi : ℕ → ℤ → ℤ
  | 0, _ => 0
  | r + 1, n => Ring.choose (n + r) r

theorem chi_succ (c : ℕ) (n : ℤ) : chi (c + 1) (n + 1) = chi (c + 1) n + chi c (n + 1) := by
  obtain _ | r := c
  · simp [chi]
  · simp only [chi, Nat.cast_succ]
    rw [← add_assoc, Ring.choose_succ_succ, add_comm]; congr 2; ring

variable {k : Type} [Field k] {X : Variety k} [X.Projective] (V : Variables X b)

omit [Fintype σ] in
theorem euler_Q (U : Finset σ) (g : ι → ℤ) : (V.Q U).euler (V.d g) = ∏ j, chi (count b U j) (g j) := by
  classical
  induction U using Finset.strongInduction generalizing g with | _ U ih =>
  by_cases! c : ∃ j, count b U j = 0
  · obtain ⟨j, c⟩ := c
    rw [Mod.euler_of_null (V.null c.not_gt), prod_eq_zero (mem_univ j) (by rw [c, chi])]
  let F (g : ι → ℤ) := (V.Q U).euler (V.d g) - ∏ j, chi (count b U j) (g j)
  have per (j) : Periodic F (Pi.single j 1) := fun g => by
    obtain ⟨s, hs, rfl⟩ := count_pos.1 (c j).bot_lt
    obtain ⟨q, inj, ex, surj⟩ := V.exact hs
    have := (ShortExact.of_exact inj ex surj).euler .of_finite (V.d g)
    rw [Mod.euler_twist, Mod.euler_twist, ← map_add, ih _ (erase_ssubset hs)] at this
    simp only [F, this, ← mul_prod_erase univ _ (mem_univ (b s))]
    have e (j) (h : j ∈ univ.erase (b s)) : count b (U.erase s) j = count b U j ∧ (g + Pi.single (b s) 1 : ι → ℤ) j = g j := by
      simp [count_erase hs j, ne_of_mem_erase h]
    simp +contextual only [e]
    simp only [count_erase hs (b s), ite_true, Pi.add_apply, Pi.single_eq_same, chi_succ]
    ring
  have : Periodic F (∑ j, g j • Pi.single j 1) :=
    sum_induction _ _ (fun _ _ => Periodic.add_period) (periodic_with_period_zero F) fun j _ => (per j).zsmul _
  rw [← pi_eq_sum_univ'] at this
  refine sub_eq_zero.1 (this.eq.trans (sub_eq_zero.2 ?_))
  rw [(V.good_Q (g := 0) fun j => by simpa using (c j).bot_lt).euler, map_zero, prod_eq_one fun j _ => ?_]
  · have : (V.Q U).deg 0 = k ∙ Submodule.Quotient.mk 1 := by
      rw [← Set.image_singleton]
      exact (congrArg _ (V.zero.antisymm ((Submodule.span_singleton_le_iff_mem _ _).2 X.one_mem))).trans (Submodule.map_span ..)
    rw [this, finrank_span_singleton ((Submodule.Quotient.mk_eq_zero _).not.2 (V.one_notMem _))]; rfl
  · obtain ⟨r, e⟩ := Nat.exists_eq_succ_of_ne_zero (c j)
    simp [e, chi, Ring.choose_natCast]

variable {r : ι → ℕ} (hr : ∀ j, Nat.card (b ⁻¹' {j}) = r j + 1)
include hr

theorem euler (g : ι → ℤ) : X.O.euler (V.d g) = ∏ j, Ring.choose (g j + r j) (r j) := by
  simpa only [Mod.euler, Mod.h, ← (V.equiv _ _).finrank_eq, count_univ, hr, chi] using V.euler_Q univ g

theorem h_eq (i : ℕ) (g : ι → ℤ) :
    X.O.h i (V.d g) = if i = ∑ j with g j < 0, r j then (∏ j, Ring.choose (g j + r j) (r j)).natAbs else 0 := by
  have z (i) (n : i ≠ ∑ j with g j < 0, r j) : X.O.h i (V.d g) = 0 := by
    have : (X.O.H i).deg (V.d g) = ⊥ := by_contra fun h => n (by simpa only [hr, Nat.add_sub_cancel] using (V.H_ne_bot h).2.2)
    rw [Mod.h, this, finrank_bot]
  split_ifs with e
  · rw [← V.euler hr, Mod.euler, finsum_eq_single _ i fun j n => by simp [z j (e ▸ n)]]
    simp [Int.natAbs_mul]
  · exact z i e

end Variables
end RamanujanBound.Variety.Shift
