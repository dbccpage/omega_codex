import Gln.GaussianModel.Varieties.Transfer.FactorLatticeTerm
noncomputable section
namespace GaussianVarieties.Transfer
open Matrix Filter Topology GaussianCohomology
open Fintype (card)
open scoped Kronecker
variable {𝒪 K B I J α Λ : Type} [CommRing 𝒪] [Field K] [Algebra 𝒪 K] [Algebra K Qbar] [CommRing B] [Fintype J] [Fintype α] [Ring Λ] [Norm Λ] [Neumann Λ] {S : Blocks}

abbrev Moving (S : Blocks) := {k // S.moving k}

abbrev Leg (S : Blocks) := Σ k : Moving S, Spare (S.factor k).Var

def monomials (S : Blocks) (g : S.ι → ℤ) : Set (S.Var →₀ ℕ) := {μ | ∀ k, μ.split k ∈ degrees _ (g k)}

structure Course (m : J → S.Mark) (a : S.ι → ℝ) (l : Ultrafilter I) where
  σ : S.ι → Qbar →+* Qbar
  u : S.ι → I → ℝ
  g : S.ι → I → ℤ
  n (k j) : I → Fin (m j k).length → ℕ
  moving (k) : S.moving k → Tendsto (u k) l atTop ∧ Tendsto (fun i => g k i / u k i) l (𝓝 (a k)) ∧ ∀ j, Tends (m j k) l (u k) (n k j)
  same (k) : ¬S.moving k → σ k = .id _
  fixed (k) : ¬S.moving k → ∀ i, u k i = 1 ∧ g k i = ⌈a k⌉ ∧ ∀ j, n k j i = fun t => ⌈((m j k).get t).2⌉₊

variable {m : J → S.Mark} {a : S.ι → ℝ} {l : Ultrafilter I}

def Course.ideals (C : Course m a l) (i : I) (k : S.ι) (j : J) := (exps (m j k) (C.n k j i)).map (MvPolynomial.map (C.σ k))

def Course.ideal (C : Course m a l) (i : I) (j : J) : Ideal (S.Poly Qbar) :=
  ⨆ k, ((exps (m j k) (C.n k j i)).map (MvPolynomial.map (C.σ k))).map (MvPolynomial.rename (R := Qbar) (⟨k, ·⟩))

def Like (ι : B →+* Qbar) (g : S.ι → ℤ) (N : ∀ k, J → Ideal (MvPolynomial (S.factor k).Var Qbar)) {Ω : Type} [Fintype Ω] (Q : J → Matrix Ω Ω B) : Prop :=
  ∀ d : S.ι → Σ c, J → Matrix (Fin c) (Fin c) B, (∀ k, Presents ι (degrees _ (g k)) (N k) (d k).2) →
    Below 0 Q (fun j => kron fun k => (d k).2 j) ∧ Below 0 (fun j => kron fun k => (d k).2 j) Q

theorem Presents.like {ι : B →+* Qbar} (inj : Function.Injective ι) {Ω : Type} [Fintype Ω] {Q : J → Matrix Ω Ω B} {g} {N : ∀ k, J → Ideal (MvPolynomial (S.factor k).Var Qbar)}
    (h : Presents ι (monomials S g) (fun j => ⨆ k, (N k j).map (MvPolynomial.rename (R := Qbar) (⟨k, ·⟩))) Q) : Like ι g N Q := fun d p =>
  have k := Presents.kron (e := ι) (M := (degrees _ <| g ·)) (N := N) (q := fun k => (d k).2) p
  ⟨h.below inj k, k.below inj h⟩

variable (K) in
def plainRank {L α β : Type} [Fintype L] [DecidableEq L] [Fintype β] (w : ℕ) (A : Formula (L × 𝒪 × ℝ) α β) : ℝ :=
  ((comp _ _ _ _ _ (subst (Line.jet fun _ => w) A)).map (algebraMap 𝒪 K)).rank / card (L → Fin w)

variable (K) in
inductive Course.Reads (C : Course m a l) (b : ℝ) (x : Leg S × 𝒪 × ℝ → Λ) (c : 𝒪 → Λ) (f : J → α → Λ) (r : ℝ) : Prop
  | mk {B : Type} [CommRing B] {ι : B →+* Qbar} (e : S.ι → 𝒪 →+* B) (e₀ : 𝒪 →+* B) (conj : ∀ k, ι.comp (e k) = (C.σ k).comp (toBar 𝒪 K))
    (fixed : ∀ k, ¬S.moving k → e k = e₀) {Ω : I → Type} [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)] {q : ∀ i, J → Matrix (Ω i) (Ω i) B}
    (presents : ∀ᶠ i in l, Like ι (C.g · i) (C.ideals i) (q i)) {ρ : ℝ} (pos : 0 < ρ) (size : Tendsto (fun i => card (Ω i) / S.vol (C.u · i)) l (𝓝 ρ))
    {w : Moving S → I → ℕ} (width : ∀ k, Tendsto (fun i => w k i / C.u k i) l (𝓝 b)) (𝒜 : Action B Λ l fun i => Ω i × ∀ s : Leg S, Fin (w s.1 i))
    (comm : ∀ A j p, Commute (𝒜.act A) (f j p)) (lines : ∀ s, x s = 𝒜.act fun _ => 1 ⊗ₖ Line.jet _ (s.1, e s.1.1 s.2.1, s.2.2)) (scalars : ∀ y, c y = 𝒜.act fun _ => e₀ y • 1)
    (exact : ∀ (k) {α β : Type} [Fintype α] [Fintype β] (A : Formula _ α β), Tendsto (fun i => plainRank K (w k i) A) l (𝓝 (mrank (subst (fun s => x (⟨k, s.1⟩, s.2)) A))))
    (rank : r = ρ * mrank (of fun p j => 𝒜.act (q · j ⊗ₖ 1) * f j p))

variable (S J 𝒪) in
structure Estimate where
  (b κ : ℝ)
  b_pos : 0 < b
  b_nat : ∃ n : ℕ, b = n
  κ_pos : 0 < κ
  space : Term (Leg S × 𝒪 × ℝ)
  mark : J → Term (Leg S × 𝒪 × ℝ)
  {Φ : Type}
  [fintype : Fintype Φ]
  p : J → Matrix Φ Φ 𝒪
  p_eq : (∀ k, S.moving k) → ∀ j x y, p j x y = 1

attribute [instance] Estimate.fintype

def Estimate.value (E : Estimate 𝒪 J S) (x : Leg S × 𝒪 × ℝ → Λ) (c : 𝒪 → Λ) (f : J → α → Λ) : ℝ :=
  E.κ * codim (E.space.eval (right x)) (fun j : J × E.Φ => (E.mark j.1).eval (right x)) fun j (a : α × E.Φ) => c (E.p j.1 a.2 j.2) * f j.1 a.1

variable (α) in
theorem Estimate.exists_matrices (E : Estimate 𝒪 J S) : ∃ (β γ : Type) (_ : Fintype β) (_ : Fintype γ) (A : Bool → Formula (Leg S × 𝒪 × ℝ ⊕ (J × E.Φ) × α × E.Φ) β γ),
    ∀ {Λ : Type} [Ring Λ] [Norm Λ] [Neumann Λ] (x c) (f : J → α → Λ), let r t := mrank (subst (Sum.elim x fun s => c (E.p s.1.1 s.2.2 s.1.2) * f s.1.1 s.2.1) (A t))
      E.value x c f = E.κ * (r true - r false) :=
  let ⟨β, γ, _, _, A, B, h⟩ := isRank_codim (α × E.Φ) E.space fun j : J × E.Φ => E.mark j.1
  ⟨β, γ, _, _, (cond · A B), fun x c f => congrArg _ (h _ (Sum.elim x fun s => c (E.p s.1.1 s.2.2 s.1.2) * f s.1.1 s.2.1))⟩

theorem Estimate.value_congr (E : Estimate 𝒪 J S) {F Λ' : Type} [Ring F] [Ring Λ'] [Norm Λ'] [Neumann Λ'] {x x'} {φ : F →+* Λ} {φ' : F →+* Λ'}
    (h : ∀ {α β : Type} [Fintype α] [Fintype β] (A : Matrix α β _), mrank (A.map (Sum.elim x φ)) = mrank (A.map (Sum.elim x' φ'))) (c : 𝒪 → F) (f : J → α → F) :
    E.value x (φ <| c ·) (φ <| f · ·) = E.value x' (φ' <| c ·) (φ' <| f · ·) := by
  obtain ⟨β, γ, _, _, A, e⟩ := E.exists_matrices α
  rw [e, e]
  have {Λ : Type} [Ring Λ] (x : _ → Λ) (φ : F →+* Λ) (t) : subst (Sum.elim x fun s => φ (c (E.p s.1.1 s.2.2 s.1.2)) * φ (f s.1.1 s.2.1)) (A t) =
      ((A t).map (Sum.elim (Sum.map id fun s => c (E.p s.1.1 s.2.2 s.1.2) * f s.1.1 s.2.1) fun n : ℤ => .inr (n : F))).map (Sum.elim x φ) := by
    rw [subst, Matrix.map_map]; congr 1; ext ((_ | _) | _) <;> simp
  simp only [this, h]

theorem Like.split {ι : B →+* Qbar} {Ω : Type} [Fintype Ω] {Q : J → Matrix Ω Ω B} {g : S.ι → ℤ} {N} (h : Like ι g N Q)
    (q : Moving S → Σ c, J → Matrix (Fin c) (Fin c) B) (p : {k // ¬S.moving k} → Σ c, J → Matrix (Fin c) (Fin c) B)
    (hq : ∀ k : Moving S, Presents ι (degrees _ (g k.1)) (N k) (q k).2) (hp : ∀ k : {k // ¬S.moving k}, Presents ι (degrees _ (g k.1)) (N k) (p k).2) :
    let Q' j := Transfer.kron (fun k => (p k).2 j) ⊗ₖ Transfer.kron fun k => (q k).2 j
    Below 0 Q Q' ∧ Below 0 Q' Q := by
  obtain ⟨d, ⟨⟩⟩ := (Equiv.piEquivPiSubtypeProd (S.moving ·) fun _ => Σ c, J → Matrix (Fin c) (Fin c) B).surjective (q, p)
  have k := h d fun k => if h : S.moving k then hq ⟨k, h⟩ else hp ⟨k, h⟩
  let e := (Equiv.piEquivPiSubtypeProd (S.moving ·) fun k => Fin (d k).1).trans (.prodComm ..)
  intro Q'
  have eq (j x y) : Transfer.kron (fun k => (d k).2 j) x y = Q' j (e x) (e y) := (Fintype.prod_subtype_mul_prod_subtype (S.moving ·) _).symm.trans (mul_comm ..)
  exact ⟨k.1.right (.of_eq e e eq), k.2.left (.of_eq e.symm e.symm (by simp [eq]))⟩

def uncurry {V : Type} [Fintype V] [DecidableEq V] (Ω : Type) [Fintype Ω] [DecidableEq Ω] (L : V → Type) [∀ k, Fintype (L k)] [∀ k, DecidableEq (L k)] (w : V → ℕ) :=
  (reindexRingEquiv B (.prodCongr (.refl Ω) (Equiv.piCurry fun k (_ : L k) => Fin (w k)).symm)).toRingHom

theorem jet_sigma {V : Type} [Fintype V] [DecidableEq V] {L : V → Type} [∀ k, Fintype (L k)] [∀ k, DecidableEq (L k)] (Ω : Type) [Fintype Ω] [DecidableEq Ω]
    (w : V → ℕ) (e : 𝒪 →+* B) (k) (s : L k × 𝒪 × ℝ) : 1 ⊗ₖ Line.jet (fun s : Σ k, L k => w s.1) (⟨k, s.1⟩, e s.2.1, s.2.2) =
      uncurry Ω L w (oneKroneckerHom Ω (slot (fun k => L k → Fin (w k)) k (e.mapMatrix (Line.jet _ s)))) := by
  rw [RingHom.mapMatrix_apply, jet_map']
  ext p q
  suffices Line.jet _ (⟨k, s.1⟩, e s.2.1, s.2.2) p.2 q.2 = slot (fun k => L k → Fin (w k)) k (Line.jet _ (s.1, e s.2.1, s.2.2)) (fun k l => p.2 ⟨k, l⟩) fun k l => q.2 ⟨k, l⟩ from
    congrArg ((1 : Matrix Ω Ω B) p.1 q.1 * ·) this
  refine (Fintype.prod_sigma _).trans <| Finset.prod_congr rfl fun j _ => ?_
  obtain rfl | n := eq_or_ne j k
  · simp [Line.jet]
  · simp [n, one_apply, Finset.prod_boole, funext_iff]

theorem exists_estimate [IsDedekindDomain 𝒪] [IsFractionRing 𝒪 K] [CharZero K] (good : ∀ k, S.moving k → Good 𝒪 K (S.factor k)) (defined : ∀ j k, Over K (m j k))
    (pos : ∀ k, S.moving k → 0 < a k) {ε : ℝ} (hε : 0 < ε) : ∃ E : Estimate 𝒪 J S, ∀ {I α Λ : Type} [Fintype α] [Ring Λ] [Norm Λ] [Neumann Λ] {l : Ultrafilter I}
      {C : Course m a l} {x c r} {f : J → α → Λ}, C.Reads K E.b x c f r → |r - E.value x c f| ≤ ε := by
  obtain ⟨s, hs, near⟩ := ((eventually_ge_atTop 0).and (eventually_all.2 fun k : Moving S => (good k k.2).exists_near (defined · k) (pos k k.2))).exists
  have (k : {k // ¬S.moving k}) : ∃ (c : ℕ) (q : J → Matrix (Fin c) _ 𝒪), Presents (toBar 𝒪 K) (degrees _ ⌈a k⌉) (fun j => exps (m j k) fun t => ⌈((m j k).get t).2⌉₊) q := by
    choose P _ e using (defined · k)
    exact (exists_presents_self 𝒪 _ (finite_degrees _)).imp fun _ => .imp fun _ h => h.exps e
  choose d p hp using this
  obtain ⟨θ, (hθ : 0 < θ), le, small⟩ := (eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (s := .Ioi 0) ((eventually_le_nhds one_pos).and
    (((by fun_prop : Continuous fun θ : ℝ => 2 * card J * card (∀ k, Fin (d k)) * ((θ + s) ^ card (Moving S) - s ^ card (Moving S))).tendsto 0).eventually_le_const (u := ε) (by simpa))))).exists
  obtain ⟨b, hb, near⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun k => near k θ hθ le)).natCast_atTop.exists
  choose κ hκ T near using near
  let t (j k) := (T k j).map fun s => ((⟨k, s.1⟩ : Leg S), s.2)
  refine ⟨⟨b, (∏ k, κ k)⁻¹, hb, ⟨b, rfl⟩, inv_pos.2 (Finset.prod_pos fun k _ => hκ k), .inter (t none), fun j => .sum (t j), fun j => kron (p · j),
    fun h _ _ _ => Finset.prod_eq_one fun k _ => (k.2 (h k)).elim⟩, ?_⟩
  rintro I α Λ _ _ _ _ l C x c r f @⟨B, _, ι, e, e₀, conj, fixed, Ω, _, _, Q, pres, ρ, hρ, size, w, width, 𝒜, comm, lines, scalars, exact, rfl⟩
  choose y V n q proj hq vol near using fun k : Moving S => near k (C.moving k k.2).1 (width k) (C.moving k k.2).2.1 (C.moving k k.2).2.2
  let Θ (i) (k : Moving S) := Spare (S.factor k).Var → Fin (w k i)
  let ℬ : Action B Λ l fun i => Ω i × ∀ k, Θ i k := 𝒜.comap fun i => uncurry (Ω i) _ (w · i)
  have main := ℬ.product (f := f) (fun _ => comm _) (p := fun j => (kron (p · j)).map e₀) (Q := Q) hθ.le hs hκ hρ vol (size.congr fun i => congrArg _ <|
    (Fintype.prod_of_injective _ Subtype.val_injective _ _ (fun k h => by simp [C.fixed k (by simpa using h)]) fun _ => rfl).symm)
    (fun k => (near k).mono fun _ h => h.map (e k)) (pres.mono fun i h => by
      simp only [kron_map]
      exact h.split (fun k => ⟨_, _⟩) (fun k => ⟨_, fun j => (p k j).map e₀⟩) (fun k => (hq k i).map _ _ (conj k)) fun k => by
        unfold Course.ideals
        simpa only [C.fixed k k.2, fixed k k.2] using (hp k).map _ _ (conj k))
  have swap (j) : ℬ.act (Q · j ⊗ₖ 1) = 𝒜.act (Q · j ⊗ₖ 1) := congrArg 𝒜.act <| funext fun i => ext fun _ _ => by simp [uncurry, one_apply, funext_iff, Sigma.curry, Sigma.forall]
  simp only [swap] at main
  rw [Estimate.value]
  refine (fun {x y z w : ℝ} (h : |x - y * z| ≤ ε) (e : w = z) => (e ▸ h : |x - y * w| ≤ ε)) (y := (∏ k, κ k)⁻¹) (main.trans small) ?_
  clear main near vol hq pres size swap
  let 𝒞 (k) : Action 𝒪 Λ l (Θ · k) := ℬ.comap fun i => (oneKroneckerHom _).comp ((slot (Θ i) k).comp (e k).mapMatrix)
  let φ : (∀ k i, Matrix (Θ i k) (Θ i k) 𝒪) →* Λ := ℬ.act.toMonoidHom.comp ⟨⟨fun A i => oneKroneckerHom _ (kron fun k => (A k i).map (e k)), by ext1; simp [kron_one]⟩,
    fun _ _ => by ext1; simp [← kron_mul, -oneKroneckerHom_apply]⟩
  have single (k A) : φ (Pi.mulSingle k A) = (𝒞 k).act A := congrArg ℬ.act <| funext fun i => congrArg (oneKroneckerHom _ <| kron ·) <| funext fun j => by
    obtain rfl | n := eq_or_ne j k <;> simp [*]
  have idem (j k) : IsIdempotentElem (y k j) := funext fun i => eq_of_vecMul (IsFractionRing.injective 𝒪 K) fun x => by simpa using (proj k j i).2 _ ((proj k j i).1 x)
  have term (j k) : (t j k).eval (right x) = Λ ∙ (𝒞 k).act (y k j) := by
    have eq (s) : x (⟨k, s.1⟩, s.2) = (𝒞 k).act fun _ => Line.jet _ s := (lines _).trans <| congrArg 𝒜.act <| funext fun i =>
      jet_sigma (L := fun k : Moving S => Spare (S.factor k).Var) (Ω i) (w · i) (e k) k s
    rw [(𝒞 k).eval_term (tendsto_atTop_mono (fun i => by simpa [Θ] using Nat.le_self_pow (by simp) _) (tendsto_natCast_atTop_iff.1 ((C.moving k k.2).1.num hb (width k))))
      (fun A => by simpa only [eq, plainRank] using exact k A) _ (proj k j), Term.eval_map]
    exact congrArg (Term.eval · _) (funext fun s => congrArg _ (eq s))
  simp only [Term.eval_inter, Term.eval_sum, term]
  convert codim_eq (φ (y · none)) (p := fun j : J × _ => φ (1 - y · j.1)) (f := fun j (a : α × _) => c (kron (p · j.1) a.2 j.2) * f j.1 a.1)
    fun j a => .mul_right (scalars _ ▸ Commute.map (funext fun _ => by simp) 𝒜.act) (comm ..) using 2
  · simp only [span_product φ (idem none), single]
  · ext1 j; simp only [right, ker_product φ fun k => (idem j.1 k).one_sub, single, map_sub, map_one, sub_sub_cancel]
  · ext a j
    rw [of_apply, of_apply, ← mul_assoc, ← map_mul, scalars]
    refine congrArg (· * _) (Eq.trans (congrArg 𝒜.act (funext fun i => ?_)) (map_mul 𝒜.act _ _))
    rw [Pi.mul_apply, mul_smul_one]; rfl

end GaussianVarieties.Transfer
