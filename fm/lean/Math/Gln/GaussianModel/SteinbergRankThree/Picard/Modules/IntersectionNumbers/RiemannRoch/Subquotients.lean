import Gln.GaussianModel.MaassForms.Variety.Hull.Product

namespace SteinbergRankThree.Picard.Modules.Count

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass

noncomputable section

variable {Ω : Lin} {S T : Set Site}

variable (Ω) in
@[ext] structure Four where
  (source kernel top bot : Ω.Sub Unit)

namespace Four

variable {x y : Four Ω}

@[simps] instance instMul : Mul (Four Ω) := ⟨fun x y => ⟨x.source ⊓ y.source, x.kernel ⊔ y.kernel, x.top ⊓ y.top, x.bot ⊔ y.bot⟩⟩

@[simps] instance instOne : One (Four Ω) := ⟨⟨⊤, ⊥, ⊤, ⊥⟩⟩

instance : CommMonoid (Four Ω) where
  mul_assoc _ _ _ := by ext1 <;> simp [inf_assoc, sup_assoc]
  mul_comm _ _ := by ext1 <;> simp [inf_comm, sup_comm]
  one_mul _ := by ext1 <;> simp
  mul_one _ := by ext1 <;> simp

abbrev upper (x : Four Ω) : Ω.Sub Unit := x.source ⊓ x.top

abbrev lower (x : Four Ω) : Ω.Sub Unit := x.upper ⊓ x.bot

theorem upper_mul : (x * y).upper = x.upper ⊓ y.upper := inf_inf_inf_comm ..

variable [Tensor Ω]

@[simps] def move (g : Equiv.Perm Site) (x : Four Ω) : Four Ω := ⟨perm g x.source, perm g x.kernel, perm g x.top, perm g x.bot⟩

structure SubquotientOn (S : Set Site) (x : Four Ω) : Prop where
  source : GaussianFoundations.On S x.source
  kernel : GaussianFoundations.On S x.kernel
  top : GaussianFoundations.On S x.top
  bot : GaussianFoundations.On S x.bot

theorem SubquotientOn.mono (h : x.SubquotientOn S) (l : S ⊆ T) : x.SubquotientOn T := by obtain ⟨_, _, _, _⟩ := h; constructor <;> sites

theorem SubquotientOn.upper (h : x.SubquotientOn S) : GaussianFoundations.On S x.upper := Class.inf _ h.source h.top

theorem SubquotientOn.lower (h : x.SubquotientOn S) : GaussianFoundations.On S x.lower := Class.inf _ h.upper h.bot

theorem exists_on (x : Four Ω) : ∃ S : Set Site, S.Countable ∧ x.SubquotientOn S := Site.exists_large <| by
  filter_upwards [eventually_on x.source, eventually_on x.kernel, eventually_on x.top, eventually_on x.bot] with _ using SubquotientOn.mk

theorem lower_mul (a : x.SubquotientOn S) (b : y.SubquotientOn Sᶜ) : (x * y).lower = x.lower ⊓ y.upper ⊔ x.upper ⊓ y.lower := by
  have l : x.lower ⊓ y.upper ⊔ x.upper ⊓ y.lower ≤ x.upper ⊓ y.upper ⊓ (x.bot ⊔ y.bot) := by unfold lower; order
  rw [lower, upper_mul]
  refine (eq_of_le_of_rk_le l ?_).symm
  have e := excess_inf_sup_of_on_compl₂ a.upper a.bot b.upper b.bot
  have m := rk_sup_add_inf (x.lower ⊓ y.upper) (x.upper ⊓ y.lower)
  rw [show x.lower ⊓ y.upper ⊓ (x.upper ⊓ y.lower) = x.lower ⊓ y.lower by unfold lower; order, Indep.rk_inf ⟨S, a.lower, b.lower⟩,
    Indep.rk_inf ⟨S, a.lower, b.upper⟩, Indep.rk_inf ⟨S, a.upper, b.lower⟩] at m
  simp only [excess_eq_rank_sub_rank_inf₂, Indep.rk_inf ⟨S, a.upper, b.upper⟩] at e
  linarith

variable (Ω) in
def setoid : Setoid (Four Ω) where
  r x y := ∃ g, x.move g = y
  iseqv := ⟨fun _ => ⟨1, by simp [move]⟩, fun ⟨g, a⟩ => ⟨g⁻¹, by simp [← a, move]⟩, fun ⟨g, a⟩ ⟨h, b⟩ => ⟨h * g, by simp [← b, ← a, move, perm_mul]⟩⟩

end Four

variable [Tensor Ω] {x y : Four Ω}

variable (Ω) in
def Pair : Type := Quotient (Four.setoid Ω)

def Four.pair (x : Four Ω) : Pair Ω := Quotient.mk _ x

namespace Pair

theorem exists_off (Q : Pair Ω) (c : S.Countable) : ∃ (x : Four Ω) (T : Set Site), T.Countable ∧ Disjoint S T ∧ x.SubquotientOn T ∧ x.pair = Q := by
  obtain ⟨x⟩ := Q
  obtain ⟨T, t, o⟩ := x.exists_on
  obtain ⟨g, d⟩ := Site.exists_disjoint t c
  exact ⟨x.move g, _, t.image g, d, ⟨On.image o.1 g, On.image o.2 g, On.image o.3 g, On.image o.4 g⟩, (Quotient.sound (s := Four.setoid Ω) ⟨g, rfl⟩).symm⟩

theorem exists_two (Q R : Pair Ω) : ∃ (x y : Four Ω) (S : Set Site), S.Countable ∧ x.SubquotientOn S ∧ y.SubquotientOn Sᶜ ∧ x.pair = Q ∧ y.pair = R := by
  obtain ⟨x, S, s, -, a, e⟩ := Q.exists_off Set.countable_empty
  obtain ⟨y, T, -, d, b, f⟩ := R.exists_off s
  exact ⟨x, y, S, s, a, b.mono d.subset_compl_left, e, f⟩

theorem exists_mul (Q R : Pair Ω) : ∃ Z : Pair Ω, ∀ S (x y : Four Ω), x.SubquotientOn S → y.SubquotientOn Sᶜ → x.pair = Q → y.pair = R → Z = (x * y).pair := by
  obtain ⟨x, T, t, -, a, rfl⟩ := Q.exists_off Set.countable_empty
  obtain ⟨y, T', t', d, b, rfl⟩ := R.exists_off t
  refine ⟨(x * y).pair, fun S x' y' ⟨a₁, a₂, a₃, a₄⟩ ⟨b₁, b₂, b₃, b₄⟩ e e' => ?_⟩
  obtain ⟨g, rfl⟩ := Quotient.exact e.symm
  obtain ⟨h, rfl⟩ := Quotient.exact e'.symm
  obtain ⟨u, p, q⟩ := Site.exists_glue₂ (S := T ∩ g ⁻¹' S) (T := T' ∩ h ⁻¹' Sᶜ) (t.mono Set.inter_subset_left) (t'.mono Set.inter_subset_left) g h
    (d.mono Set.inter_subset_left Set.inter_subset_left)
    ((disjoint_compl_right (a := S)).mono (Set.image_subset_iff.2 Set.inter_subset_right) (Set.image_subset_iff.2 Set.inter_subset_right))
  have l {X : Ω.Sub Unit} (a : On T X) (b : On S (perm g X)) := On.congr (On.inter a (on_perm.1 b)) p
  have r {X : Ω.Sub Unit} (a : On T' X) (b : On Sᶜ (perm h X)) := On.congr (On.inter a (on_perm.1 b)) q
  refine Quotient.sound (s := Four.setoid Ω) ⟨u, ?_⟩
  ext1 <;> simp [l a.1 a₁, l a.2 a₂, l a.3 a₃, l a.4 a₄, r b.1 b₁, r b.2 b₂, r b.3 b₃, r b.4 b₄]

@[irreducible] def mul (Q R : Pair Ω) : Pair Ω := (exists_mul Q R).choose

instance instMul : Mul (Pair Ω) := ⟨mul⟩

theorem pair_mul (a : x.SubquotientOn S) (b : y.SubquotientOn Sᶜ) : x.pair * y.pair = (x * y).pair := by
  change mul _ _ = _
  unfold mul
  exact (exists_mul x.pair y.pair).choose_spec S x y a b rfl rfl

protected theorem mul_comm (Q R : Pair Ω) : Q * R = R * Q := by
  obtain ⟨x, y, S, -, a, b, rfl, rfl⟩ := exists_two Q R
  rw [pair_mul a b, pair_mul b (by rwa [compl_compl]), mul_comm]

protected theorem mul_one (Q : Pair Ω) : Q * (1 : Four Ω).pair = Q := by
  obtain ⟨x, T, -, -, a, rfl⟩ := Q.exists_off Set.countable_empty
  rw [pair_mul a ⟨Class.top _, Class.bot _, Class.top _, Class.bot _⟩, mul_one]

instance : CommMonoid (Pair Ω) where
  one := (1 : Four Ω).pair
  mul_comm := Pair.mul_comm
  mul_one := Pair.mul_one
  one_mul Q := (Pair.mul_comm ..).trans Q.mul_one
  mul_assoc P Q R := by
    obtain ⟨x, S, s, -, a, rfl⟩ := P.exists_off Set.countable_empty
    obtain ⟨y, T, t, d, b, rfl⟩ := Q.exists_off s
    obtain ⟨z, U, -, e, c, rfl⟩ := R.exists_off (s.union t)
    have ⟨_, _, _, _⟩ := a; have ⟨_, _, _, _⟩ := b; have ⟨_, _, _, _⟩ := c
    rw [pair_mul a, pair_mul b, pair_mul a, pair_mul (S := S ∪ T), mul_assoc] <;> constructor <;> (try dsimp) <;> sites

def whole : Pair Ω →* Sys Ω where
  toFun := Quotient.lift (fun x => sys x.source x.kernel) (by rintro x _ ⟨g, rfl⟩; simp)
  map_one' := rfl
  map_mul' Q R := by
    obtain ⟨x, y, S, -, a, b, rfl, rfl⟩ := exists_two Q R
    rw [pair_mul a b]; exact (sys_mul a.1 a.2 b.1 b.2).symm

def upper : Pair Ω →* Sys Ω where
  toFun := Quotient.lift (fun x => sys x.upper x.kernel) (by rintro x _ ⟨g, rfl⟩; exact sys_eq_iff.2 ⟨g, by simp [Four.upper]⟩)
  map_one' := congrArg (sys · ⊥) (inf_idem ⊤)
  map_mul' Q R := by
    obtain ⟨x, y, S, -, a, b, rfl, rfl⟩ := exists_two Q R
    rw [pair_mul a b]; exact (congrArg (sys · _) Four.upper_mul).trans (sys_mul a.upper a.2 b.upper b.2).symm

def lower : Pair Ω → Sys Ω :=
  Quotient.lift (fun x => sys x.lower x.kernel) (by rintro x _ ⟨g, rfl⟩; exact sys_eq_iff.2 ⟨g, by simp [Four.lower, Four.upper]⟩)

def of : Sys Ω →* Pair Ω where
  toFun := Quotient.lift (fun p => Four.pair ⟨p.1, p.2, ⊤, ⊥⟩) fun _ _ ⟨g, a, b⟩ => Quotient.sound (s := Four.setoid Ω) ⟨g, by simp [Four.move, a, b]⟩
  map_one' := rfl
  map_mul' X Y := by
    obtain ⟨N, A, N', A', S, -, n, a, n', a', rfl, rfl⟩ := Sys.exists_pair X Y
    rw [sys_mul n a n' a']
    exact ((pair_mul (x := ⟨N, A, ⊤, ⊥⟩) (y := ⟨N', A', ⊤, ⊥⟩) ⟨n, a, Class.top _, Class.bot _⟩ ⟨n', a', Class.top _, Class.bot _⟩).trans
      (congrArg Four.pair (by ext1 <;> simp))).symm

@[simp] theorem whole_pair : whole x.pair = sys x.source x.kernel := rfl

@[simp] theorem upper_pair : upper x.pair = sys x.upper x.kernel := rfl

@[simp] theorem lower_pair : lower x.pair = sys x.lower x.kernel := rfl

theorem of_sys (N A : Ω.Sub Unit) : of (sys N A) = Four.pair ⟨N, A, ⊤, ⊥⟩ := rfl

@[simp] theorem whole_of (X : Sys Ω) : whole (of X) = X := by obtain ⟨N, A, rfl⟩ := X.exists_rep; rfl

@[simp] theorem upper_of (X : Sys Ω) : upper (of X) = X := by obtain ⟨N, A, rfl⟩ := X.exists_rep; simp [of_sys, Four.upper]

@[simp] theorem lower_mul (Q : Pair Ω) (X : Sys Ω) : lower (Q * of X) = lower Q * X := by
  obtain ⟨x, S, s, -, o, rfl⟩ := Q.exists_off Set.countable_empty
  obtain ⟨N, A, T, -, d, n, a, rfl⟩ := X.exists_off s
  have b : Four.SubquotientOn Sᶜ ⟨N, A, ⊤, ⊥⟩ := ⟨On.compl n d, On.compl a d, Class.top _, Class.bot _⟩
  rw [of_sys, pair_mul o b, lower_pair, Four.lower_mul o b, lower_pair, sys_mul o.lower o.2 b.1 b.2]
  simp [Four.lower, Four.upper]

end Pair

end

end SteinbergRankThree.Picard.Modules.Count
