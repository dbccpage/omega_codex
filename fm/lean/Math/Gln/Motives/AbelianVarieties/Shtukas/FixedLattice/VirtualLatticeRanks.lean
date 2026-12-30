import Mathlib

noncomputable section
namespace ShtukaTheory.Speed
open AddSubgroup

variable {E H : Type*} [Ring E] [AddCommGroup H] [Module E H]

variable (H) in
abbrev op (x : E) : H →+ H := DistribSMul.toAddMonoidHom H x

def Sized (N : ℝ → AddSubgroup H) (x : E) (b : ℝ) : Prop := ∀ τ, ∀ y ∈ N τ, x • y ∈ N (τ + b)

variable (E H) in
structure FilteredSubgroupSystem where
  r : ℕ
  N : ℝ → AddSubgroup H
  D : AddSubgroup H → Prop
  dim : AddSubgroup H → ℝ
  mono : Monotone N
  zero : N 0 = ⊥
  ball (τ) : D (N τ)
  le {P} : D P → ∃ τ, P ≤ N τ
  sup {P P'} : D P → D P' → D (P ⊔ P')
  map {P} {x : E} {b} : D P → Sized N x b → D (P.map (op H x))
  comap {P P'} {x : E} {b} : D P → D P' → Sized N x b → D (P ⊓ P'.comap (op H x))
  modular {P P'} : D P → D P' → dim (P ⊔ P') + dim (P ⊓ P') = dim P + dim P'
  dim_mono {P P'} : D P → D P' → P ≤ P' → dim P ≤ dim P'
  dim_map {P} {x : E} {b} : D P → Sized N x b → dim (P.map (op H x)) + dim (P ⊓ (op H x).ker) = dim P
  dim_ball {τ} : 0 ≤ τ → dim (N τ) = r * τ

namespace FilteredSubgroupSystem
variable (Z : FilteredSubgroupSystem E H) {P P' S S' : AddSubgroup H} {x x' m m' : E} {a a' b : ℝ}

theorem bot : Z.D ⊥ := Z.zero ▸ Z.ball 0
theorem dim_bot : Z.dim ⊥ = 0 := by rw [← Z.zero, Z.dim_ball le_rfl, mul_zero]

variable {Z}

theorem _root_.ShtukaTheory.Speed.Sized.mono (h : Sized Z.N x a) (le : a ≤ b) : Sized Z.N x b :=
  fun τ y k => Z.mono (by linarith) (h τ y k)
theorem _root_.ShtukaTheory.Speed.Sized.mul (h : Sized Z.N x a) (k : Sized Z.N x' b) : Sized Z.N (x * x') (a + b) :=
  fun τ y e => by rw [mul_smul]; exact Z.mono (by linarith) (h _ _ (k τ y e))
theorem _root_.ShtukaTheory.Speed.Sized.add (h : Sized Z.N x a) (k : Sized Z.N x' a) : Sized Z.N (x + x') a :=
  fun τ y e => by rw [add_smul]; exact add_mem (h τ y e) (k τ y e)
theorem sized_one : Sized Z.N (1 : E) 0 := fun _ _ => by simp
theorem sized_zero : Sized Z.N (0 : E) a := fun _ _ _ => by simp

variable (Z)

def ops : Subring E where
  carrier := {x | ∃ b, Sized Z.N x b}
  one_mem' := ⟨0, sized_one⟩
  zero_mem' := ⟨0, sized_zero⟩
  mul_mem' := fun ⟨_, h⟩ ⟨_, k⟩ => ⟨_, h.mul k⟩
  add_mem' := fun ⟨a, h⟩ ⟨b, k⟩ => ⟨_, (h.mono (le_max_left a b)).add (k.mono (le_max_right a b))⟩
  neg_mem' := fun ⟨a, h⟩ => ⟨a, fun τ y e => by rw [neg_smul]; exact neg_mem (h τ y e)⟩

def Loc (S : AddSubgroup H) : Prop := ∀ ⦃P⦄, Z.D P → Z.D (P ⊓ S)

def gap (P S : AddSubgroup H) : ℝ := Z.dim P - Z.dim (P ⊓ S)

structure IsInt (m : E) (a : ℝ) : Prop where
  nonneg : 0 ≤ a
  comm (x : E) : Commute m x
  sized : Sized Z.N m a
  divide {τ y} : y ∈ Z.N (τ + a) → ∃ u ∈ Z.N a, ∃ z ∈ Z.N τ, y = u + m • z
  cancel {τ τ' y} : y ∈ Z.N τ' → m • y ∈ Z.N (τ + a) → y ∈ Z.N τ

def mult (m : E) : AddSubgroup H := (⨆ τ, Z.N τ).map (op H m)

def rank (m : E) (a : ℝ) (x : E) : ℝ := Z.gap (Z.N a) ((Z.mult m).comap (op H x))

variable {Z}

theorem mem_mult {y : H} : y ∈ Z.mult m ↔ ∃ z, (∃ τ, z ∈ Z.N τ) ∧ m • z = y := by
  simp [mult, mem_iSup_of_directed Z.mono.directed_le]

theorem loc (h : Z.D S) : Z.Loc S := fun P k => by
  convert Z.comap k h sized_one using 2; ext; simp

theorem Loc.comap (h : Z.Loc S) (hx : x ∈ Z.ops) : Z.Loc (S.comap (op H x)) := fun P k => by
  obtain ⟨b, hx⟩ := hx
  convert Z.comap k (h (Z.map k hx)) hx using 1
  exact le_antisymm (fun y e => ⟨e.1, ⟨y, e.1, rfl⟩, e.2⟩) fun y e => ⟨e.1, e.2.2⟩

theorem loc_ker (hx : x ∈ Z.ops) : Z.Loc (op H x).ker := (loc Z.bot).comap hx

theorem IsInt.eq_zero (h : Z.IsInt m a) {τ y} (k : y ∈ Z.N τ) (e : m • y = 0) : y = 0 := by
  simpa [Z.zero] using h.cancel (τ := 0) k (by simp [e])

theorem IsInt.loc (h : Z.IsInt m a) : Z.Loc (Z.mult m) := fun P k => by
  obtain ⟨τ, le⟩ := Z.le k
  convert FilteredSubgroupSystem.loc (Z.map (Z.ball (τ - a)) h.sized) k using 1
  refine le_antisymm (fun y e => ⟨e.1, ?_⟩) fun y ⟨e, z, a, b⟩ => ⟨e, mem_mult.2 ⟨z, ⟨_, a⟩, b⟩⟩
  obtain ⟨z, ⟨_, hz⟩, rfl⟩ := mem_mult.1 e.2
  exact ⟨z, h.cancel hz (by simpa using le e.1), rfl⟩

theorem gap_mono (h : Z.Loc S) (p : Z.D P) (p' : Z.D P') (le : P ≤ P' ⊔ S) : Z.gap P S ≤ Z.gap P' S := by
  have c := h (Z.sup p p')
  have a := Z.modular p c
  have b := Z.modular p' c
  rw [← inf_assoc, inf_sup_self] at a
  rw [← inf_assoc, inf_of_le_left (le_sup_right : P' ≤ _)] at b
  have := Z.dim_mono (Z.sup p c) (Z.sup p' c) (sup_le (fun y e => by
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_sup.1 (le e)
    exact add_mem_sup hu ⟨by simpa using sub_mem (mem_sup_left e) (mem_sup_right (S := P) hu), hv⟩) le_sup_right)
  unfold gap; linarith

theorem gap_anti (h : Z.Loc S) (h' : Z.Loc S') (p : Z.D P) (le : ∀ y ∈ P, y ∈ S → y ∈ S') : Z.gap P S' ≤ Z.gap P S :=
  sub_le_sub_left (Z.dim_mono (h p) (h' p) fun y e => ⟨e.1, le y e.1 e.2⟩) _

theorem gap_map (h : Z.Loc S) (p : Z.D P) (hx : x ∈ Z.ops) : Z.gap (P.map (op H x)) S = Z.gap P (S.comap (op H x)) := by
  have q := h.comap hx p
  obtain ⟨b, hx⟩ := hx
  have u := Z.dim_map p hx
  have v := Z.dim_map q hx
  rw [inf_assoc, inf_of_le_right (ker_le_comap _ _), show (P ⊓ S.comap (op H x)).map (op H x) = P.map (op H x) ⊓ S from
    SetLike.coe_injective (Set.image_inter_preimage (op H x) P S)] at v
  unfold gap; linarith

theorem smul_mem_mult (h : Z.IsInt m a) (hx : x ∈ Z.ops) {y} (e : y ∈ Z.mult m) : x • y ∈ Z.mult m := by
  obtain ⟨z, ⟨_, hz⟩, rfl⟩ := mem_mult.1 e
  obtain ⟨b, hx⟩ := hx
  exact mem_mult.2 ⟨_, ⟨_, hx _ _ hz⟩, by rw [smul_smul, smul_smul, h.comm]⟩

theorem IsInt.gap_le (h : Z.IsInt m a) (hx : x ∈ Z.ops) (p : Z.D P) :
    Z.gap P ((Z.mult m).comap (op H x)) ≤ Z.rank m a x := by
  obtain ⟨τ, le⟩ := Z.le p
  refine gap_mono (h.loc.comap hx) p (Z.ball _) fun y e => ?_
  obtain ⟨u, hu, z, hz, rfl⟩ := h.divide (τ := τ - a) (y := y) (by simpa using le e)
  exact add_mem_sup hu (smul_mem_mult h hx (mem_mult.2 ⟨z, ⟨_, hz⟩, rfl⟩))

theorem IsInt.gap_eq (h : Z.IsInt m a) (hx : x ∈ Z.ops) {τ} (le : a ≤ τ) :
    Z.gap (Z.N τ) ((Z.mult m).comap (op H x)) = Z.rank m a x :=
  (h.gap_le hx (Z.ball _)).antisymm (gap_mono (h.loc.comap hx) (Z.ball _) (Z.ball _) (le_sup_of_le_left (Z.mono le)))

theorem IsInt.rank_one (h : Z.IsInt m a) : Z.rank m a 1 = Z.r * a := by
  have : Z.N a ⊓ (Z.mult m).comap (op H (1 : E)) = ⊥ := eq_bot_iff.2 fun y ⟨u, v⟩ => by
    obtain ⟨z, ⟨_, hz⟩, e⟩ := mem_mult.1 v
    replace e : m • z = y := by simpa using e
    have : z = 0 := by simpa [Z.zero] using h.cancel (τ := 0) hz (by simpa [e] using u)
    simp [← e, this]
  rw [rank, gap, this, dim_bot, sub_zero, Z.dim_ball h.nonneg]

theorem IsInt.rank_mul (h : Z.IsInt m a) (h' : Z.IsInt m' a') (hx : x ∈ Z.ops) :
    Z.rank (m * m') (a + a') (m * x) = Z.rank m' a' x := by
  rw [← h'.gap_eq hx (le_add_of_nonneg_left h.nonneg), rank, gap, gap]
  congr 2
  obtain ⟨b, hx⟩ := hx
  ext y
  refine and_congr_right fun hy => (mem_mult.trans (exists_congr fun z => and_congr_right fun ⟨τ, hz⟩ => ?_)).trans mem_mult.symm
  change (m * m') • z = (m * x) • y ↔ m' • z = x • y
  rw [mul_smul, mul_smul]
  exact ⟨fun e => sub_eq_zero.1 (h.eq_zero (sub_mem (Z.mono (le_max_left _ _) (h'.sized _ _ hz))
    (Z.mono (le_max_right _ _) (hx _ _ hy))) (by rw [smul_sub, e, sub_self])), congrArg _⟩

end FilteredSubgroupSystem

structure IsRank {T : Type*} [CommRing T] (ρ : T → ℝ) : Prop where
  dvd {x y} : y ∣ x → ρ x ≤ ρ y
  add (x y) : ρ (x + y) ≤ ρ x + ρ y
  frob {x y z} : z ∣ x → x * y = 0 → ρ x + ρ (z * y) ≤ ρ z

open FilteredSubgroupSystem in
theorem FilteredSubgroupSystem.IsInt.exists_rank {Z : FilteredSubgroupSystem E H} {S : Type*} [CommRing S] (π : S →+* E) (o : ∀ s, π s ∈ Z.ops) {m : S} {a : ℝ}
    (h : Z.IsInt (π m) a) : ∃ ρ : S ⧸ Ideal.span {m} → ℝ, IsRank ρ ∧ ∀ x, ρ (Ideal.Quotient.mk _ x) = Z.rank (π m) a (π x) := by
  let f := Ideal.Quotient.mk (Ideal.span {m})
  have sj : Function.Surjective f := Ideal.Quotient.mk_surjective
  let K (x : S) := (Z.mult (π m)).comap (op H (π x))
  have L (x) : Z.Loc (K x) := h.loc.comap (o x)
  have key {x z : S} (d : f z ∣ f x) {τ y} (hy : y ∈ Z.N τ) (k : y ∈ K z) : y ∈ K x := by
    obtain ⟨c, d⟩ := d
    obtain ⟨c, rfl⟩ := sj c
    obtain ⟨w, e⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (d.trans (map_mul f _ _).symm))
    obtain rfl : x = c * z + m * w := by linear_combination e
    obtain ⟨b, hb⟩ := o w
    change π _ • y ∈ Z.mult _
    rw [map_add, map_mul, map_mul, add_smul, mul_smul, mul_smul]
    exact add_mem (smul_mem_mult h (o c) k) (mem_mult.2 ⟨_, ⟨_, hb _ _ hy⟩, rfl⟩)
  have dvd {x z : S} (d : f z ∣ f x) : Z.rank (π m) a (π x) ≤ Z.rank (π m) a (π z) :=
    gap_anti (L _) (L _) (Z.ball _) fun _ => key d
  obtain ⟨ρ, e⟩ : ∃ ρ : S ⧸ Ideal.span {m} → ℝ, ∀ x, ρ (f x) = Z.rank (π m) a (π x) :=
    ⟨fun x => Z.rank (π m) a (π (Function.surjInv sj x)), fun x =>
      (dvd (Function.surjInv_eq sj _).symm.dvd).antisymm (dvd (Function.surjInv_eq sj _).dvd)⟩
  refine ⟨ρ, ⟨@fun x y => ?_, fun x y => ?_, @fun x y z => ?_⟩, e⟩
  all_goals obtain ⟨x, rfl⟩ := sj x; obtain ⟨y, rfl⟩ := sj y
  · rw [e, e]; exact dvd
  · rw [← map_add, e, e, e]
    have p := L x (Z.ball a)
    have q := L y (Z.ball a)
    have u := Z.modular p q
    have v := Z.dim_mono (Z.sup p q) (Z.ball a) (sup_le inf_le_left inf_le_left)
    have w := Z.dim_mono (FilteredSubgroupSystem.loc q p) (L (x + y) (Z.ball a)) fun z k => ⟨k.1.1, by
      change π _ • z ∈ Z.mult _
      rw [map_add, add_smul]; exact add_mem k.1.2 k.2.2⟩
    simp only [rank, gap, K] at u v w ⊢; linarith
  · obtain ⟨z, rfl⟩ := sj z
    intro d xy
    rw [← map_mul, e, e, e]
    obtain ⟨b, hb⟩ := o y
    have u := h.gap_eq (o x) (le_max_left a (a + b))
    have v := h.gap_eq (o z) (le_max_left a (a + b))
    have w := gap_mono (L z) (Z.map (Z.ball a) hb) (L x (Z.ball (max a (a + b)))) <| le_sup_of_le_left <| by
      rintro _ ⟨t, ht, rfl⟩
      refine ⟨Z.mono (le_max_right _ _) (hb _ _ ht), ?_⟩
      simpa [K, mul_smul] using key (x := x * y) (z := 0) (by rw [map_mul, xy, map_zero]) ht (by simp [K])
    rw [gap_map (L z) (Z.ball a) (o y), show (K z).comap (op H (π y)) = K (z * y) by ext; simp [K, mul_smul], gap, gap,
      show Z.N (max a (a + b)) ⊓ K x ⊓ K z = Z.N (max a (a + b)) ⊓ K z from
        le_antisymm (fun _ k => ⟨k.1.1, k.2⟩) fun _ k => ⟨⟨k.1, key d k.1 k.2⟩, k.2⟩] at w
    simp only [rank, gap, K] at u v w ⊢; linarith

namespace IsRank
variable {T : Type*} [CommRing T] {ρ : T → ℝ} (h : IsRank ρ)
include h

theorem orth {e x y : T} (a : e * x = x) (b : e * y = 0) : ρ (x + y) = ρ x + ρ y := by
  refine (h.add _ _).antisymm ?_
  convert h.frob (x := x) (y := 1 - e) (z := x + y) ⟨e, by linear_combination -a - b⟩ (by linear_combination -a) using 3
  linear_combination a + b

theorem compl {e : T} (a : e * e = e) (x : T) : ρ (x * e) + ρ (x * (1 - e)) = ρ x := by
  rw [← h.orth (e := e) (by linear_combination x * a) (by linear_combination -x * a)]; congr 1; ring

theorem double {q e : T} (qq : q * q = 0) (one : ρ 1 = 2 * ρ q) (a : e * e = e) : ρ e = 2 * ρ (q * e) := by
  have k (e : T) := h.frob (x := q * e) (y := q) (z := e) (dvd_mul_left _ _) (by linear_combination e * qq)
  have u := k e
  have v := k (1 - e)
  have w := h.compl a 1
  rw [mul_comm _ q] at u v
  rw [one_mul, one_mul] at w
  linarith [h.compl a q]

def once {T : Type*} [Ring T] (e f : Fin 4 → T) : T :=
  f 0 * e 1 * e 2 * e 3 + e 0 * f 1 * e 2 * e 3 + e 0 * e 1 * f 2 * e 3 + e 0 * e 1 * e 2 * f 3

theorem four {q : T} (qq : q * q = 0) (one : ρ 1 = 2 * ρ q) {x y σ : Fin 4 → T} (xy : ∀ k, x k * y k = q)
    (u : ∀ k, q ∣ (x k + y k) * σ k - 1) :
    ρ (∏ k, x k) = 2 * ρ (q * ∏ k, x k * σ k) + ρ (q * once (x * σ) (1 - x * σ)) := by
  have ex (k) : ∃ e w : T, e * e = e ∧ x k * σ k = e + q * w ∧ x k ∣ e + q * (1 - e) ∧ e + q * (1 - e) ∣ x k := by
    obtain ⟨w, hw⟩ := u k
    have xy := xy k
    generalize x k = x, y k = y, σ k = σ at *
    obtain ⟨s, hs, hσ⟩ : ∃ s, y * s = 1 - x * s ∧ σ = s + q * w * σ :=
      ⟨σ * (1 - q * w), by linear_combination (1 - q * w) * hw - w ^ 2 * qq, by ring⟩
    obtain ⟨t, ht⟩ : ∃ t, t = x * s := ⟨_, rfl⟩
    rw [← ht] at hs
    have tt : t * (1 - t) = q * s ^ 2 := by rw [← hs, ht, ← xy]; ring
    have sq : (t * (1 - t)) ^ 2 = 0 := by rw [tt]; linear_combination s ^ 4 * qq
    obtain ⟨e, he⟩ : ∃ e, e = t ^ 2 * (3 - 2 * t) := ⟨_, rfl⟩
    have ee : e * e = e := by rw [he]; linear_combination (-(3 - 2 * t) * (1 + 2 * t)) * sq
    obtain ⟨c, hc⟩ : ∃ c, 1 - e = y * c := ⟨s * (1 - t) * (1 + 2 * t), by
      rw [he]; linear_combination (-(1 - t) * (1 + 2 * t)) * hs⟩
    refine ⟨e, x * w * σ + s ^ 2 * (1 - 2 * t), ee, by rw [he]; linear_combination x * hσ - ht + (1 - 2 * t) * tt,
      ⟨s * t * (3 - 2 * t) + y * (1 - e), by linear_combination he + t * (3 - 2 * t) * ht - (1 - e) * xy⟩,
      x * e + c * (1 - e), ?_⟩
    have xc : x * (1 - e) = q * c := by linear_combination x * hc + c * xy
    linear_combination (1 - e) * xc + (-2 * x + c + q * x - q * c) * ee
  choose e w ee hw d d' using ex
  have P (k) : IsIdempotentElem (e k) := ee k
  have id : (∏ k, e k) * ∏ k, e k = ∏ k, e k := by rw [← Finset.prod_mul_distrib]; simp only [ee]
  have z (t : T) : q ^ 2 * t = 0 := by rw [sq, qq, zero_mul]
  have cg {a b : T} (h : Ideal.Quotient.mk (Ideal.span {q}) a = Ideal.Quotient.mk _ b) : q * a = q * b := by
    obtain ⟨c, k⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 h)
    linear_combination q * k + c * qq
  have e1 : q * ∏ k, x k * σ k = q * ∏ k, e k := cg (by simp [hw])
  have e2 : q * once (x * σ) (1 - x * σ) = q * once e (1 - e) := cg (by
    simp only [once, Pi.sub_apply, Pi.mul_apply, hw]; simp)
  have e3 : ∏ k, (e k + q * (1 - e k)) = ∏ k, e k + q * once e (1 - e) := by
    have m (a b c d : T) : (a + q * b) * (c + q * d) = a * c + q * (a * d + b * c) := by linear_combination b * d * qq
    simp only [Fin.prod_univ_four, m, once, Pi.sub_apply, Pi.one_apply]; ring
  rw [e1, e2, ← h.double qq one id, ← h.orth id, ← e3]
  · exact (h.dvd (Finset.prod_dvd_prod_of_dvd _ _ fun k _ => d' k)).antisymm
      (h.dvd (Finset.prod_dvd_prod_of_dvd _ _ fun k _ => d k))
  · simp only [Fin.prod_univ_four, once, Pi.sub_apply, Pi.one_apply]
    linear_combination -q * ((e 1 * e 2 * e 3) ^ 2 * ee 0 + (e 0 * e 2 * e 3) ^ 2 * ee 1 + (e 0 * e 1 * e 3) ^ 2 * ee 2 +
      (e 0 * e 1 * e 2) ^ 2 * ee 3)

end IsRank
end ShtukaTheory.Speed
