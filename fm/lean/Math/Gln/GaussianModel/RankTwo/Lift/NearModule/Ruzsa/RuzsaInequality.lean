import Gln.GaussianModel.RankTwo.Heights.Frames.RuzsaLengths

namespace RankTwoForms.Lift.Near
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Heights Heights.Space Set
variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {v : Weight P} {m : P → ℝ} {θ μ ρ τ e r : ℝ} {R : K.Sub Unit} {N C F : Space K P} {X Y I J L Z : K.Mod Unit}

structure Part (N : Space K P) (X : K.Mod Unit) : Prop where
  valid : N.Valid
  le : X ≤ N.lat
  lies : Lies N.sites X

structure Full (N : Space K P) (X : K.Mod Unit) : Prop extends Part N X where
  within : N.lat ≲ X

theorem Full.lat (n : N.Valid) : Full N N.lat := ⟨⟨n, le_rfl, n.lies⟩, .rfl⟩

theorem Full.zero (h : N.IsRel v R e μ) (θ : ℝ) (p : 0 ≤ θ := by positivity) : Full N (N.zero θ R) := ⟨⟨h.valid, N.zero_le θ R, h.lies θ⟩, by within⟩

theorem Part.mul (x : Part N X) (y : Part F Y) (d : Disjoint N.sites F.sites) : Part (N * F) (X * Y) :=
  ⟨x.valid.mul y.valid d, mul_le_lat x.valid y.valid d x.le y.le x.lies y.lies, Lies.mul (Lies.inl x.lies) (Lies.inr y.lies)⟩

theorem Part.times (x : Part N X) (f : F.Valid) (d : Disjoint N.sites F.sites) : Part (N * F) (X * F.lat) := x.mul (Full.lat f).toPart d

theorem Full.times (x : Full N X) (f : F.Valid) (d : Disjoint N.sites F.sites) : Full (N * F) (X * F.lat) := by
  have := x.lies; have := x.valid.lies; have := f.lies
  exact ⟨x.toPart.times f d, Space.lat_mul x.valid f d ▸ x.within.mul (.refl F.lat)⟩

theorem Full.sup (x : Full N X) (y : Part N Y) : Full N (X ⊔ Y) := ⟨⟨x.valid, sup_le x.le y.le, Class.sup _ x.lies y.lies⟩, x.within.trans_le le_sup_left⟩

theorem Part.within_full (x : Part N X) (y : Full N Y) : X ≲ Y := x.le.trans_within y.within

theorem Part.share_times (x : Part N X) (f : F.Valid) (d : Disjoint N.sites F.sites) (v m) : (N * F).share v m (X * F.lat) = N.share v m X :=
  share_mul_right x.valid f d v m (by sites [x.lies]) x.le.within

section
variable (f : F.Valid) (c : C.Valid) (nf : Disjoint N.sites F.sites) (nc : Disjoint N.sites C.sites) (fc : Disjoint F.sites C.sites)
  (j : Full (N * F) J) (z : Full (N * C) Z)
include f c nf nc fc j z

theorem Full.triple : Full (N * (F * C)) (Z * F.lat ⊔ J * C.lat) := by
  have a := z.times f (disjoint_union_left.2 ⟨nf, fc.symm⟩); have b := j.times c (disjoint_union_left.2 ⟨nc, fc⟩)
  rw [mul_assoc] at a b; rw [mul_comm C] at a
  exact a.sup b.toPart

theorem Part.petridis (x : Part N X) (h : HasRatio F.sites F.lat r X J) (p : 0 ≤ r := by positivity) :
    len (X * (F * C).lat) (Z * F.lat ⊔ J * C.lat) ≤ r * len (X * C.lat) Z := by
  have := x.lies; have := f.lies; have := c.lies
  have : Lies (N.sites ∪ F.sites) J := j.lies
  have : Lies (N.sites ∪ C.sites) Z := z.lies
  have w : F.lat • X ≲ J := (mul_comm F.lat X).le.trans_within ((x.times f nf).within_full j)
  have w' : C.lat • X ≲ Z := (mul_comm C.lat X).le.trans_within ((x.times c nc).within_full z)
  have h := h.smul { countable := f.countable, within := w } C.lat (by sites) (by sites) (by sites) (by within) p (C.lat • X ⊓ Z) inf_le_left (by within) (by sites)
  rw [len_inf] at h
  rw [Space.lat_mul f c fc, mul_comm X, mul_comm X, mul_assoc, mul_comm Z, mul_comm J]
  exact (len_mono_right _ (sup_le_sup_right (smul_le_right inf_le_right) _)
    (((Within.refl F.lat).smul (Y := C.lat • X) (Y' := C.lat • X ⊓ Z) (by within)).trans (.of_le le_sup_left))).trans h

variable [v.IsMean] (k : ∀ z, m z ∈ Icc 0 θ)
include k

theorem Part.le_triple (x : Part N X) (b : (F * C).toSample₂.BalancedAt v θ e μ) (p : 0 < θ := by positivity) (q : 0 ≤ μ := by positivity) :
    μ * (N.rank * (F.rank * C.rank)) * (N.share v m X - (N * C).share v m Z - (N * F).share v m J - θ * e) ≤ len (X * (F * C).lat) (Z * F.lat ⊔ J * C.lat) := by
  have n := x.valid; have o := f.mul c fc; have s := j.triple f c nf nc fc z; have := Bdd.of_mem k
  have d : Disjoint N.sites (F * C).sites := disjoint_union_right.2 ⟨nf, nc⟩
  obtain ⟨t, t0, w⟩ := s.within.exists_pos
  have l : X ⊔ twist t N.lat ≤ N.lat := sup_le x.le (twist_le _ t0.le)
  have h := le_len_mul n o d b k l (by within) (by sites [x.lies, n.lies]) s.le s.within
  rw [sup_mul_eq (by sites [x.lies, o.lies]) (by sites [n.lies, o.lies]), twist_mul, ← Space.lat_mul n o d, len_sup_of_le w] at h
  have s₁ := z.share_times f (disjoint_union_left.2 ⟨nf, fc.symm⟩) v m
  have s₂ := j.share_times c (disjoint_union_left.2 ⟨nc, fc⟩) v m
  rw [mul_assoc] at s₁ s₂; rw [mul_comm C] at s₁
  refine (mul_le_mul_of_nonneg_left ?_ (mul_nonneg q s.valid.rank_pos.le)).trans h
  linarith [s.valid.share_sup_le v m _ _ s.le.within, n.share_mono v (le_sup_left (a := X)) (fun z => le_refl (m z)) l.within]

theorem Part.le_len (x : Part N X) (b : (F * C).toSample₂.BalancedAt v θ e μ) (h : HasRatio F.sites F.lat (ρ * F.rank) X J) (p : 0 < θ := by positivity)
    (q : 0 ≤ μ := by positivity) (o : 0 ≤ ρ := by positivity) :
    μ * (N.rank * C.rank) * (N.share v m X - (N * C).share v m Z - (N * F).share v m J - θ * e) ≤ ρ * len (X * C.lat) Z :=
  have := f.rank_pos
  le_of_mul_le_mul_left (by linarith [x.le_triple f c nf nc fc j z k b, x.petridis f c nf nc fc j z h]) this

variable (l : Part N L) (b : (F * C).toSample₂.BalancedAt v θ e (ρ * μ)) (sj : (N * F).share v m J ≤ θ * e) (sz : (N * C).share v m Z ≤ θ * e)
  (mult : ∀ I ≤ L, Lies N.sites I → len (I * C.lat) Z ≤ μ * (N.rank * C.rank) * (N.share v m I + 3 * (θ * τ ^ 2))) (small : e ≤ τ ^ 2) (t1 : τ ≤ 1)
include l b sj sz mult small t1

theorem Part.ruzsa (p : 0 < θ := by positivity) (m0 : 0 < μ := by positivity) (r0 : 0 < ρ := by positivity) (t0 : 0 < τ := by positivity) :
    ∃ X ≤ L, L ≲ X ∧ Lies N.sites X ∧ N.share v m X ≤ 6 * θ * τ ∧
      ∀ I ≤ L, L ≲ I → Lies N.sites I → (1 - τ) * ρ * F.rank * len L X + len (X * F.lat) J ≤ ρ * F.rank * len L I + len (I * F.lat) J := by
  have := l.lies; have := f.lies; have := f.rank_pos; have := c.rank_pos; have := l.valid.rank_pos; have t2 := sub_nonneg.2 t1
  have pen : IsPencil F.sites F.lat L J := { countable := f.countable, within := (mul_comm F.lat L).le.trans_within ((l.times f nf).within_full j) }
  obtain ⟨X, h⟩ := pen.exists_isHallMin ((1 - τ) * ρ * F.rank)
  have x : Part N X := ⟨l.valid, h.le.trans l.le, h.lies l.lies (union_comm .. ▸ j.lies)⟩
  refine ⟨X, h.le, h.within, x.lies, le_of_mul_le_mul_left (a := ρ * μ * (N.rank * C.rank) * τ) ?_ (by positivity), fun I i w o => ?_⟩
  · linear_combination x.le_len f c nf nc fc j z k b h.hasRatio + (1 - τ) * ρ * mult X h.le x.lies +
      ρ * μ * (N.rank * C.rank) * (sj + sz + 3 * θ * (small + τ ^ 2 * t0))
  · rw [mul_comm I, mul_comm X, mul_eq_smul, mul_eq_smul]
    linear_combination h.eq.trans_le (pen.hallLen_le _ i) + τ * ρ * F.rank * len_nonneg L I

theorem Part.expands {h Λ : ℝ} (hull : ∀ I ≤ L, L ≲ I → Λ * (θ * h - N.share v m I) ≤ len L I) (i : I ≤ L) (w : L ≲ I) (o : Lies N.sites I) (h1 : h ≤ 1)
    (p : 0 < θ := by positivity) (m0 : 0 < μ := by positivity) (r0 : 0 < ρ := by positivity) (t0 : 0 < τ := by positivity) (l0 : 0 ≤ Λ := by positivity) :
    ρ * F.rank * (Λ * θ * (h - 7 * τ)) ≤ ρ * F.rank * len L I + len (I * F.lat) J := by
  obtain ⟨X, x, u, -, s, a⟩ := l.ruzsa f c nf nc fc j z k b sj sz mult small t1
  have := f.rank_pos; have := sub_nonneg.2 t1
  linear_combination a I i w o + (1 - τ) * ρ * F.rank * (hull X x u + Λ * s) + len_nonneg (X * F.lat) J + τ * ρ * F.rank * Λ * θ * (h1 + 6 * t0)

end

theorem len_zero_le [v.IsMean] (r : N.IsRel v R e μ) (b : N.toSample₂.BalancedAt v θ e μ) (x : X ≤ N.lat) (p : 0 < θ := by positivity) (q : 0 ≤ μ := by positivity) :
    len X (N.zero θ R) ≤ μ * N.rank * (N.share v (fun _ => θ) X + 3 * (θ * e)) := by
  have h := r.valid.len_le b (fun _ => ⟨p.le, le_rfl⟩) (N.zero_le θ R) x
  have := r.valid.rank_pos
  simp only [Weight.const, Weight.IsMean.mass_eq, one_mul] at h
  linear_combination h + r.len_zero θ + μ * N.rank * r.share_zero (fun _ => le_refl θ)

end RankTwoForms.Lift.Near
