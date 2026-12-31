import Gln.Reciprocity.AllWeights.PadicHodgeTheory.HodgeTateWeights.TwistDefs

noncomputable section

universe u v w

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

variable {p : ℕ} [Fact p.Prime] {Γ A : Type} [CommRing A] [Algebra ℤ_[p] A] {S : Setting p Γ A}

namespace Double

section
variable {M : SemilinearOperatorModule.{u} S} {N : SemilinearOperatorModule.{v} S} {L : SemilinearOperatorModule.{w} S}

def zero (M : SemilinearOperatorModule.{u} S) (N : SemilinearOperatorModule.{v} S) : M.Hom N := ⟨0, fun g _ => (map_zero (N.act g)).symm⟩

def comp (g : N.Hom L) (f : M.Hom N) : M.Hom L := ⟨g.f ∘ₗ f.f, fun γ x => by simp [f.comm, g.comm]⟩

def comb (f g : M.Hom N) (z : ℤ) : M.Hom N := ⟨f.f + z • g.f, fun γ x => by simp [f.comm, g.comm]⟩

def pr {ι : Type} (N : ι → SemilinearOperatorModule.{v} S) (i : ι) : (SemilinearOperatorModule.pi N).Hom (N i) :=
  ⟨{ toFun x := x i, map_add' _ _ := rfl, map_smul' _ _ := rfl }, fun _ _ => rfl⟩

def piHom {ι : Type} {N : ι → SemilinearOperatorModule.{v} S} (f : ∀ i, M.Hom (N i)) : M.Hom (SemilinearOperatorModule.pi N) :=
  ⟨{ toFun x i := (f i).f x
     map_add' _ _ := funext fun i => map_add (f i).f _ _
     map_smul' _ _ := funext fun i => map_smul (f i).f _ _ }, fun g x => funext fun i => (f i).comm g x⟩

def sqMap (f : M.Hom N) {Z B : Submodule A M.X} {Z' B' : Submodule A N.X} (hZ : M.Stable Z) (hB : M.Stable B)
    (hZ' : N.Stable Z') (hB' : N.Stable B') (z : ∀ x ∈ Z, f.f x ∈ Z') (b : ∀ x ∈ B, f.f x ∈ B') :
    (M.sq Z B hZ hB).Hom (N.sq Z' B' hZ' hB') where
  f := Submodule.mapQ _ _ (f.f.restrict z) fun x hx => b x hx
  comm g x := by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact congrArg (Submodule.Quotient.mk (p := B'.submoduleOf Z')) (Subtype.ext (f.comm g y))

theorem sq_pi {ι : Type} {N : ι → SemilinearOperatorModule.{v} S} {Z B : Submodule A (SemilinearOperatorModule.pi N).X} {Z' B' : ∀ i, Submodule A (N i).X}
    (hZ : (SemilinearOperatorModule.pi N).Stable Z) (hB : (SemilinearOperatorModule.pi N).Stable B) (hZ' : ∀ i, (N i).Stable (Z' i)) (hB' : ∀ i, (N i).Stable (B' i))
    (z : ∀ x, x ∈ Z ↔ ∀ i, (pr N i).f x ∈ Z' i) (b : ∀ x, x ∈ B ↔ ∀ i, (pr N i).f x ∈ B' i) :
    ∃ f : ((SemilinearOperatorModule.pi N).sq Z B hZ hB).Hom (SemilinearOperatorModule.pi fun i => (N i).sq (Z' i) (B' i) (hZ' i) (hB' i)), Function.Bijective f.f := by
  refine ⟨piHom fun i => sqMap (pr N i) hZ hB (hZ' i) (hB' i) (fun x h => (z x).1 h i) fun x h => (b x).1 h i, ?_, fun y => ?_⟩
  · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    refine (Submodule.Quotient.mk_eq_zero _).2 ((b y).2 fun i => ?_)
    have : Submodule.Quotient.mk (p := (B' i).submoduleOf (Z' i)) ⟨(pr N i).f y.1, (z y.1).1 y.2 i⟩ = 0 := congrFun hx i
    exact ((Submodule.Quotient.mk_eq_zero ((B' i).submoduleOf (Z' i))).1 this :)
  · choose x hx using fun i => Submodule.Quotient.mk_surjective ((B' i).submoduleOf (Z' i)) (y i)
    exact ⟨Submodule.Quotient.mk (p := B.submoduleOf Z) ⟨fun i => x i, (z _).2 fun i => (x i).2⟩, funext hx⟩

end

theorem Hq_eq_zero_of_W_le {K : Cx.{u} S} {U V : K.Sub} {m : ℕ} (h : U.W m ≤ V.W m) (x : (Cx.QuotientComplexCohomology U V m).X) : x = 0 := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_sup_left (h y.2.1))

abbrev AntidiagonalIndex (m : ℕ) := {c : ℕ × ℕ // c.1 + c.2 = m}

instance (m : ℕ) : Finite (AntidiagonalIndex m) :=
  Finite.of_injective (fun c => (⟨c.1.1, by have := c.2; omega⟩ : Fin (m + 1))) fun c c' h => by
    have h1 : c.1.1 = c'.1.1 := congrArg Fin.val h
    have := c.2
    have := c'.2
    exact Subtype.ext (Prod.ext h1 (by omega))

variable {k : ℕ} (D : DoubleComplexDecalage.{u} S k)

def T (m : ℕ) : SemilinearOperatorModule.{u} S := SemilinearOperatorModule.pi fun c : AntidiagonalIndex m => (D.K c.1.1).X c.1.2

def co {m : ℕ} (a q : ℕ) (h : a + q = m) : (T D m).Hom ((D.K a).X q) := pr (fun c : AntidiagonalIndex m => (D.K c.1.1).X c.1.2) ⟨(a, q), h⟩

theorem T_ext {m : ℕ} {x y : (T D m).X} (h : ∀ a q h, (co D a q h).f x = (co D a q h).f y) : x = y :=
  funext fun c => h c.1.1 c.1.2 c.2

def dv (m : ℕ) : ∀ a q : ℕ, a + q = m + 1 → (T D m).Hom ((D.K a).X q)
  | _, 0, _ => zero _ _
  | a, q + 1, h => comp ((D.K a).d q) (co D a q (by omega))

def dh (m : ℕ) : ∀ a q : ℕ, a + q = m + 1 → (T D m).Hom ((D.K a).X q)
  | 0, _, _ => zero _ _
  | a + 1, q, h => comp (D.h a q) (co D a q (by omega))

def dt (m : ℕ) : (T D m).Hom (T D (m + 1)) := piHom fun c => comb (dv D m _ _ c.2) (dh D m _ _ c.2) ((-1) ^ c.1.2)

variable {m : ℕ}

theorem component_totalDifferential (a q h) (x : (T D m).X) :
    (co D a q h).f ((dt D m).f x) = (dv D m a q h).f x + (-1 : ℤ) ^ q • (dh D m a q h).f x := rfl

theorem verticalDifferential_zero (a h) (x : (T D m).X) : (dv D m a 0 h).f x = 0 := rfl

theorem dv_succ_apply (a q h) (x : (T D m).X) : (dv D m a (q + 1) h).f x = ((D.K a).d q).f ((co D a q (by omega)).f x) := rfl

theorem horizontalDifferential_zero (q h) (x : (T D m).X) : (dh D m 0 q h).f x = 0 := rfl

theorem dh_succ_apply (a q h) (x : (T D m).X) : (dh D m (a + 1) q h).f x = (D.h a q).f ((co D a q (by omega)).f x) := rfl

def tot : Cx.{u} S where
  X := T D
  d := dt D
  dd m x := T_ext D fun a q h => by
    have hh := fun a q => (D.ex a q).apply_apply_eq_zero
    rcases a with _ | _ | a <;> rcases q with _ | _ | q <;>
      simp [component_totalDifferential, verticalDifferential_zero, dv_succ_apply, horizontalDifferential_zero, dh_succ_apply, hh, D.h_d, Cx.dd, pow_succ]

theorem W_anti (a q : ℕ) : Antitone fun j => (D.W a j).W q := antitone_nat_of_succ_le fun j => D.W_le a j q

def DecalageFiltration (s m : ℕ) : Submodule A (T D m).X := ⨅ c : AntidiagonalIndex m, ((D.W c.1.1 (s - c.1.1)).W c.1.2).comap (co D _ _ c.2).f

theorem mem_decalageFiltration {s : ℕ} {x : (T D m).X} : x ∈ DecalageFiltration D s m ↔ ∀ a q h, (co D a q h).f x ∈ (D.W a (s - a)).W q :=
  (Submodule.mem_iInf _).trans ⟨fun H a q h => H ⟨(a, q), h⟩, fun H c => H _ _ c.2⟩

theorem dh_mem_filtration {s : ℕ} {x : (T D m).X} (hx : x ∈ DecalageFiltration D s m) (z : ℤ) :
    ∀ a q h, z • (dh D m a q h).f x ∈ (D.W a (s + 1 - a)).W q
  | 0, _, _ => zsmul_mem (zero_mem _) z
  | a + 1, q, h => by
    rw [Nat.add_sub_add_right, dh_succ_apply]
    exact zsmul_mem (D.h_mem _ _ _ _ ((mem_decalageFiltration D).1 hx a q _)) z

theorem verticalDifferential_mem {s : ℕ} {x : (T D m).X} (hx : x ∈ DecalageFiltration D s m) : ∀ a q h, (dv D m a q h).f x ∈ (D.W a (s - a)).W q
  | _, 0, _ => zero_mem _
  | a, q + 1, _ => (D.W a _).d_mem _ _ ((mem_decalageFiltration D).1 hx a q _)

theorem verticalDifferential_mem_boundaries {s : ℕ} {x : (T D m).X} (hx : x ∈ DecalageFiltration D s m) : ∀ a q h, (dv D m a q h).f x ∈ (D.W a (s - a)).bd q
  | _, 0, _ => zero_mem _
  | a, q + 1, _ => ⟨_, (mem_decalageFiltration D).1 hx a q _, rfl⟩

def F (s : ℕ) : (tot D).Sub where
  W := DecalageFiltration D s
  st m g x hx := (mem_decalageFiltration D).2 fun a q h => (D.W a (s - a)).st q g _ ((mem_decalageFiltration D).1 hx a q h)
  d_mem m x hx := (mem_decalageFiltration D).2 fun a q h =>
    add_mem (verticalDifferential_mem D hx a q h) (W_anti D a q (by omega : s - a ≤ s + 1 - a) (dh_mem_filtration D hx _ a q h))

theorem cycle_iff (s : ℕ) (x : (T D m).X) : x ∈ DecalageFiltration D s m ⊓ (DecalageFiltration D (s + 1) (m + 1)).comap (dt D m).f ↔
    ∀ a q h, (co D a q h).f x ∈ (D.W a (s - a)).W q ⊓ ((D.W a (s + 1 - a)).W (q + 1)).comap ((D.K a).d q).f := by
  constructor
  · rintro ⟨h1, h2⟩ a q h
    refine ⟨(mem_decalageFiltration D).1 h1 a q h, ?_⟩
    have := (mem_decalageFiltration D).1 h2 a (q + 1) (by omega)
    rw [component_totalDifferential] at this
    exact (Submodule.add_mem_iff_left _ (dh_mem_filtration D h1 _ _ _ _)).1 this
  · intro H
    have h1 : x ∈ DecalageFiltration D s m := (mem_decalageFiltration D).2 fun a q h => (H a q h).1
    refine ⟨h1, (mem_decalageFiltration D).2 fun a q h => add_mem ?_ (dh_mem_filtration D h1 _ a q h)⟩
    cases q with
    | zero => exact zero_mem _
    | succ q => exact (H a q _).2

theorem bd_iff (s : ℕ) (x : (T D m).X) : x ∈ DecalageFiltration D (s + 1) m ⊔ (F D s).bd m ↔
    ∀ a q h, (co D a q h).f x ∈ (D.W a (s + 1 - a)).W q ⊔ (D.W a (s - a)).bd q := by
  have h0 : ∀ a, (D.W a (s + 1 - a)).W 0 ⊔ (D.W a (s - a)).bd 0 = (D.W a (s + 1 - a)).W 0 := fun a => sup_bot_eq _
  cases m with
  | zero =>
    have : DecalageFiltration D (s + 1) 0 ⊔ (F D s).bd 0 = DecalageFiltration D (s + 1) 0 := sup_bot_eq _
    rw [this, mem_decalageFiltration]
    refine forall₃_congr fun a q h => ?_
    obtain rfl : q = 0 := by omega
    rw [h0]
  | succ m =>
    constructor
    · intro H a q h
      obtain ⟨v, hv, _, ⟨y, hy, rfl⟩, rfl⟩ := Submodule.mem_sup.1 H
      exact add_mem (Submodule.mem_sup_left ((mem_decalageFiltration D).1 hv a q h))
        (add_mem (Submodule.mem_sup_right (verticalDifferential_mem_boundaries D hy a q h)) (Submodule.mem_sup_left (dh_mem_filtration D hy _ a q h)))
    · intro H
      have : ∀ c : AntidiagonalIndex m, ∃ y ∈ (D.W c.1.1 (s - c.1.1)).W c.1.2, (co D c.1.1 (c.1.2 + 1) (by have := c.2; omega)).f x -
          ((D.K c.1.1).d c.1.2).f y ∈ (D.W c.1.1 (s + 1 - c.1.1)).W (c.1.2 + 1) := fun c => by
        obtain ⟨v, hv, _, ⟨y, hy, rfl⟩, e⟩ := Submodule.mem_sup.1 (H c.1.1 (c.1.2 + 1) (by have := c.2; omega))
        exact ⟨y, hy, by rw [← e, add_sub_cancel_right]; exact hv⟩
      choose y hy hy' using this
      have h1 : (y : (T D m).X) ∈ DecalageFiltration D s m := (mem_decalageFiltration D).2 fun a q h => hy ⟨(a, q), h⟩
      refine Submodule.mem_sup.2 ⟨x - (dt D m).f y, (mem_decalageFiltration D).2 fun a q h => ?_, _, ⟨y, h1, rfl⟩, sub_add_cancel _ _⟩
      change (co D a q h).f x - ((dv D m a q h).f y + (-1 : ℤ) ^ q • (dh D m a q h).f y) ∈ _
      rw [← sub_sub]
      refine sub_mem ?_ (dh_mem_filtration D h1 _ a q h)
      cases q with
      | zero => exact sub_mem ((h0 a).le (H a 0 h)) (zero_mem _)
      | succ q => exact hy' ⟨(a, q), by omega⟩

theorem graded (s m : ℕ) : ∃ f : (Cx.QuotientComplexCohomology (F D s) (F D (s + 1)) m).Hom
    (SemilinearOperatorModule.pi fun c : AntidiagonalIndex m => Cx.QuotientComplexCohomology (D.W c.1.1 (s - c.1.1)) (D.W c.1.1 (s + 1 - c.1.1)) c.1.2), Function.Bijective f.f :=
  sq_pi (N := fun c : AntidiagonalIndex m => (D.K c.1.1).X c.1.2) _ _ _ _
    (fun x => (cycle_iff D s x).trans ⟨fun H c => H _ _ c.2, fun H a q h => H ⟨(a, q), h⟩⟩)
    fun x => (bd_iff D s x).trans ⟨fun H c => H _ _ c.2, fun H a q h => H ⟨(a, q), h⟩⟩

end Double

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
