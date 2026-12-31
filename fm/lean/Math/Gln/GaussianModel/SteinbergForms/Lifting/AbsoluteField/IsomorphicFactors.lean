import Gln.GaussianModel.SteinbergForms.Lifting.AbsoluteField.KunnethTotals

noncomputable section

namespace SteinbergForms.Lifting.Field
open Finset GaussianFoundations Maass SteinbergForms.Cycle Function Factors IntegralOperators Topology
open Filter hiding curry
open RankTwoForms (ValuedField)

variable {K K₁ K' : Lin} [Tensor K] [ValuedField K] [Tensor K₁] [ValuedField K₁] [Tensor K'] [ValuedField K'] {n : ℕ} [NeZero n] {ι κ I : Type} {U V : Set Site} {x : ℝ}

def Iso (g h : IntegralOperators K) (X Y : K.Sub Unit) : Prop := (∀ v ∈ X, val g v ∈ Y ∧ val h (val g v) = v) ∧ ∀ v ∈ Y, val h v ∈ X ∧ val g (val h v) = v

namespace Iso
variable {g h g' h' : IntegralOperators K} {X Y X' Y' A : K.Sub Unit}

theorem bot : Iso g h ⊥ ⊥ := by simp [Iso]

variable (p : Iso g h X Y)
include p

theorem inf (q : Iso g h X' Y') : Iso g h (X ⊓ X') (Y ⊓ Y') :=
  ⟨fun v m => ⟨⟨(p.1 v m.1).1, (q.1 v m.2).1⟩, (p.1 v m.1).2⟩, fun v m => ⟨⟨(p.2 v m.1).1, (q.2 v m.2).1⟩, (p.2 v m.1).2⟩⟩

theorem sup (q : Iso g h X' Y') : Iso g h (X ⊔ X') (Y ⊔ Y') := by
  have k {g h : IntegralOperators K} {X Y X' Y'} (p : Iso g h X Y) (q : Iso g h X' Y') : ∀ v ∈ X ⊔ X', val g v ∈ Y ⊔ Y' ∧ val h (val g v) = v := fun _ s => by
    obtain ⟨a, m, b, n, rfl⟩ := Lin.Sub.mem_sup.1 s
    exact ⟨Lin.Sub.mem_sup.2 ⟨_, (p.1 a m).1, _, (q.1 b n).1, by simp⟩, by simp [p.1 a m, q.1 b n]⟩
  exact ⟨k p q, k (And.symm p) (And.symm q)⟩

theorem inf_off (a : g ∈ onSites K U) (b : h ∈ onSites K U) (o : On Uᶜ A) : Iso g h (X ⊓ A) (Y ⊓ A) :=
  ⟨fun v m => ⟨⟨(p.1 v m.1).1, image_le_of_on a o (Lin.Map.mem_image.2 ⟨v, m.2, rfl⟩)⟩, (p.1 v m.1).2⟩,
    fun v m => ⟨⟨(p.2 v m.1).1, image_le_of_on b o (Lin.Map.mem_image.2 ⟨v, m.2, rfl⟩)⟩, (p.2 v m.1).2⟩⟩

theorem trans (q : Iso g' h' Y A) : Iso (g' * g) (h * h') X A :=
  ⟨fun v m => have k := p.1 v m; ⟨(q.1 _ k.1).1, (congrArg _ (q.1 _ k.1).2).trans k.2⟩, fun v m => have k := q.2 v m; ⟨(p.2 _ k.1).1, (congrArg _ (p.2 _ k.1).2).trans k.2⟩⟩

theorem rk_eq : rk X = rk Y :=
  have k {g h : IntegralOperators K} {X Y} (p : Iso g h X Y) : rk X ≤ rk Y := (rk_mono fun v m => Lin.Map.mem_image.2 ⟨_, p.1 v m⟩).trans (Lin.Map.rk_image_le ..)
  (k p).antisymm (k (And.symm p))

theorem image_le (q : Iso g' h' X' Y') {a b} (e : b * g = g' * a) (l : (val a).image X ≤ X') : (val b).image Y ≤ Y' := Lin.Map.image_le_iff.2 fun v m =>
  Lin.Map.mem_preimage.2 ((p.2 v m).2 ▸ (congr(val $e (val h v)) : val b _ = _) ▸ (q.1 _ (l (Lin.Map.mem_image.2 ⟨_, (p.2 v m).1, rfl⟩))).1)

end Iso

namespace Action
open CategoryTheory
variable [Fintype κ] [DecidableEq κ] {A : Nets κ n} {σ : (κ → ℕ) → Type} [∀ a, Fintype (σ a)] {ρ ρ' : Action A.degrees σ (IntegralOperators K)} {g h : (κ → ℕ) → IntegralOperators K}
  {S : ι → A.Parts} {ν : Nets.Sides ι κ} {W : ℕ} {Φ : Nets.Functional S ν W} {l : Filter I}

variable (ρ ρ' g) in
def Commutes : Prop := ∀ a b, ∀ s ∈ A.hom a b, ∀ x y, ρ'.act a b x y s * g a = g b * ρ.act a b x y s

variable (ρ ρ' g h) in
structure Embeds (P Q : (κ → ℕ) → K.Sub Unit) : Prop where
  stable : ρ.Stable P
  comm : ρ.Commutes ρ' g
  maps (a) : ∀ v ∈ P a, val (g a) v ∈ Q a ∧ ∀ x y, val (h a * g a * ρ.act a a x y 1) v = val (ρ.act a a x y 1) v

theorem Embeds.ranks_eq {P Q} (p : Embeds ρ ρ' g h P Q) (q : Embeds ρ' ρ h g Q P) {D : RamanujanBound.LenCat ℚ} (E : Coef (IntegralOperators K) D) :
    ((ρ.part P).on E).ranks = ((ρ'.part Q).on E).ranks := by
  have mem (X : K.Sub Unit) v : val (proj X) v ∈ X := range_proj.le (Lin.Map.mem_image.2 ⟨v, trivial, rfl⟩)
  have ex {ρ ρ' : Action A.degrees σ (IntegralOperators K)} {g h P Q} (p : Embeds ρ ρ' g h P Q) (q : ρ'.Stable Q) : (∃ f : (ρ.part P).on E ⟶ (ρ'.part Q).on E,
      ∀ a x, f.app a ≫ (frame _ E).ι a x = (frame _ E).ι a x ≫ E.hom (g a)) ∧ ∀ a x, ((ρ.part P).frame E).ι a x ≫ E.hom (g a) ≫ E.hom (h a) = (frame _ E).ι a x := by
    refine ⟨Presents.exists_hom' _ _ _ fun a b s m x z => ?_, fun a y => (frame _ E).ext' fun x => ?_⟩
    · simp only [E.hom_comp, ← map_sum, p.stable.cuts.act, q.cuts.act]
      rw [← ρ.mul_one m, sum_mul, Finset.mul_sum]
      refine congrArg _ (sum_congr rfl fun y _ => ?_)
      rw [mul_assoc, mul_assoc, (mul_eq_right (proj_idem (X := Q a))).2 (Lin.Map.image_le_iff.2 fun v _ => Lin.Map.mem_preimage.2 (range_proj.ge
        (p.maps a _ (p.stable (A.degrees.one_mem a) x y (Lin.Map.mem_image.2 ⟨_, mem _ v, rfl⟩))).1)), ← mul_assoc, p.comm a b s m]; simp only [mul_assoc]
    simp only [Presents.π_ι, Presents.π_ι_assoc, E.hom_comp, p.stable.cuts.act]
    exact congrArg _ (IntegralOperators.ext (DFunLike.ext _ _ fun v => (p.maps a _ (mem _ v)).2 x y))
  obtain ⟨⟨u, a⟩, b⟩ := ex p q.stable
  obtain ⟨⟨v, c⟩, d⟩ := ex q p.stable
  exact Degrees.Mod.ranks_congr ⟨u, v, Degrees.Mod.hom_ext fun _ => (frame _ E).ext (by simp [c, reassoc_of% a, b]),
    Degrees.Mod.hom_ext fun _ => (frame _ E).ext (by simp [a, reassoc_of% c, d])⟩

theorem Stable.embeds {P Q} (s : ρ.Stable P) (c : ρ.Commutes ρ' g) (i : ∀ a, Iso (g a) (h a) (P a) (Q a)) : Embeds ρ ρ' g h P Q ∧ ρ'.Stable Q :=
  ⟨⟨s, c, fun a v m => ⟨((i a).1 v m).1, fun x y => ((i a).1 _ (s (A.degrees.one_mem a) x y (Lin.Map.mem_image.2 ⟨v, m, rfl⟩))).2⟩⟩,
    fun a b _ m x y => (i a).image_le (i b) (c a b _ m x y) (s m x y)⟩

theorem stable_map (τ : Transport K K') {P} : (ρ.map τ.hom).Stable (τ.emb <| P ·) ↔ ρ.Stable P := by
  simp only [Stable, map_act, τ.val_hom, ← Hom.map_image, Emb.le_iff]

variable [Finite ι]

theorem HasPart.transfer (long : Φ.IsLong) (q : ℚ →+* IntegralOperators K) (q₁ : ℚ →+* IntegralOperators K₁) {τ : Transport K K'} {u : Transport K₁ K'} {ρ₁ : Action A.degrees σ (IntegralOperators K₁)}
    (small : ρ₁.Small S) {P : I → (κ → ℕ) → K.Sub Unit} {Q : I → (κ → ℕ) → K₁.Sub Unit} {g h}
    (a : ∀ i, Embeds (ρ.map τ.hom) (ρ₁.map u.hom) g h (τ.emb <| P i ·) (u.emb <| Q i ·))
    (b : ∀ i, Embeds (ρ₁.map u.hom) (ρ.map τ.hom) h g (u.emb <| Q i ·) (τ.emb <| P i ·)) (has : ρ.HasPart Φ l P x) : ρ₁.HasPart Φ l Q x := by
  obtain ⟨D, E, deep, -⟩ := exists_deep A σ (τ.hom.comp q)
  have down {K : Lin} [Tensor K] [ValuedField K] (τ : Transport K K') : Deep atTop fun θ => (E θ).comap τ.hom :=
    have p θ t : ((E θ).comap τ.hom).rk (IntegralOperators.power K t) = (E θ).rk (IntegralOperators.power K' t) := (E θ).isRank.congr (τ.lattice_power t)
    ⟨by simpa only [Coef.Torsion, p] using! deep.1, deep.2, by simpa only [p] using deep.3⟩
  have same {K : Lin} [Tensor K] [ValuedField K] {τ : Transport K K'} {ρ : Action A.degrees σ (IntegralOperators K)} {P} (s : (ρ.map τ.hom).Stable (τ.emb <| P ·)) θ :
      ((ρ.part P).on ((E θ).comap τ.hom)).ranks = (((ρ.map τ.hom).part (τ.emb <| P ·)).on (E θ)).ranks := by
    have idem X : τ.hom (proj X) * τ.hom (proj X) = τ.hom (proj X) := by rw [← map_mul, proj_idem]
    have r X : (val (τ.hom (proj X))).range = τ.emb X := .trans (by simp [τ.val_hom, -range_proj]) (congrArg (τ.emb ·) range_proj)
    have c := s.cuts_of (fun _ => idem _) fun _ => r _
    refine .trans (funext fun m => ?_) (c.ranks_congr _ s.cuts (fun _ => (mul_eq_right proj_idem).2 (by rw [r, range_proj])) fun _ => (mul_eq_right (idem _)).2 (by rw [r, range_proj]))
    rw [ranks_on, ranks_on]; simp only [c.act, ((stable_map τ).1 s).cuts.act, map_act, ← map_mul]; rfl
  have e i θ := ((same (a i).stable θ).trans ((a i).ranks_eq (b i) _)).trans (same (b i).stable θ).symm
  have k := (has_iff q long (down τ) has.2.small).1 has.2
  exact ⟨fun i => (stable_map u).1 (b i).stable, (has_iff q₁ long (down u) fun _ => small.restrict _).2 ⟨fun _ => (small.restrict _).tors ((down u).torsion _),
    by simpa only [← Nets.defectOf_ranks, e] using k.2, by simpa only [e] using k.3⟩⟩

end Action

variable (τ : Transport K K') (u : Transport K₁ K')

structure Twin (X : Factor n K) where
  sites : Set Site
  act (a b : Fin 2 → ℕ) (x y : ℕ) : X.Y.B →+ IntegralOperators K₁
  countable : sites.Countable
  act_mem (a b : Fin 2 → ℕ) (x y : ℕ) (s : X.Y.B) : act a b x y s ∈ onSites K₁ sites
  act_mul {a b c : Fin 2 → ℕ} {s t : X.Y.B} : s ∈ X.Y.nets.hom b c → t ∈ X.Y.nets.hom a b →
    ∀ x z, ∑ y ∈ range (X.dim b), act b c y z s * act a b x y t = act a c x z (s * t)
  small (t : ℝ) : ∀ᶠ k : ℕ in atTop, ∀ a x y, IntegralOperators.power K₁ t ∣ act a a x y (X.cut.ϖ ^ k)
  (g h : (Fin 2 → ℕ) → onSites K' sites)
  mem (a b : Fin 2 → ℕ) (x y : ℕ) (s : X.Y.B) : τ.hom (X.act a b x y s) ∈ onSites K' sites ∧ u.hom (act a b x y s) ∈ onSites K' sites
  comm {a b : Fin 2 → ℕ} {s : X.Y.B} : s ∈ X.Y.nets.hom a b → ∀ x y,
    u.hom (act a b x y s) * g a = g b * τ.hom (X.act a b x y s) ∧ τ.hom (X.act a b x y s) * h a = h b * u.hom (act a b x y s)
  inverse (a : Fin 2 → ℕ) (x y : ℕ) : (h a).1 * g a * τ.hom (X.act a a x y 1) = τ.hom (X.act a a x y 1) ∧ (g a).1 * h a * u.hom (act a a x y 1) = u.hom (act a a x y 1)

variable {τ u}

abbrev Twin.factor {X : Factor n K} (T : Twin τ u X) (b : Bool) : Factor n K₁ :=
  ⟨X.Y, X.q, X.cut.only b, X.dim, T.sites, T.act, T.countable, T.act_mem, T.act_mul, by cases b <;> exact T.small⟩

variable (τ u) in
structure IsomorphicFactorData (R : Factors n K ι) where
  get (c : ι) : Twin τ u (R.get c)
  disjoint : Pairwise fun c d => Disjoint (get c).sites (get d).sites
  rat : Nonempty (ℚ →+* IntegralOperators K₁)

namespace IsomorphicFactorData
variable {R : Factors n K ι} (T : IsomorphicFactorData τ u R) (b : ι → Bool)

abbrev factors : Factors n K₁ ι := ⟨fun c => (T.get c).factor (b c), T.disjoint, T.rat⟩
abbrev one (c : ι) : IsomorphicFactorData τ u (R.one c) := ⟨fun _ => T.get c, Subsingleton.pairwise, T.rat⟩

variable [Fintype ι] [DecidableEq ι]

def mul : (∀ c, onSites K' (T.get c).sites) →* IntegralOperators K' :=
  .noncommPiCoprod (fun _ => (Subring.subtype _).toMonoidHom) fun _ _ z a b => commute_of_disjoint a.2 b.2 (T.disjoint z)

theorem mul_single (c v) : T.mul (Pi.mulSingle c v) = v := MonoidHom.noncommPiCoprod_mulSingle ..

def g (d : ι × Fin 2 → ℕ) : IntegralOperators K' := T.mul fun c => (T.get c).g (curry d c)
def h (d : ι × Fin 2 → ℕ) : IntegralOperators K' := T.mul fun c => (T.get c).h (curry d c)

theorem entry_comm {a c s} (m : s ∈ R.nets.hom a c) (x y) : u.hom ((T.factors b).entry a c x y s) * T.g a = T.g c * τ.hom (R.entry a c x y s) ∧
    τ.hom (R.entry a c x y s) * T.h a = T.h c * u.hom ((T.factors b).entry a c x y s) := by
  let _ := Amalgam.ratAlgebra R.rat.some
  let _ := Amalgam.ratAlgebra T.rat.some
  let _ := Amalgam.ratAlgebra (τ.hom.comp R.rat.some)
  obtain ⟨e, eq⟩ : ∃ e : R.nets.B →+ IntegralOperators K₁, e = (T.factors b).entry a c x y := ⟨_, rfl⟩
  rw [← eq]
  refine R.induction m (by simp) (by simp +contextual [add_mul, mul_add]) (by simp +contextual [map_rat_smul]) fun s m => ?_
  have p : τ.hom (R.entry a c x y (Nets.pi.pure _ s)) = T.mul fun i => ⟨_, ((T.get i).mem (curry a i) (curry c i) (x i) (y i) (s i)).1⟩ := R.entry_pure s ▸
    map_noncommProd _ _ (fun i _ j _ z => commute_of_disjoint (Factor.act_mem ..) (Factor.act_mem ..) (R.disjoint z)) τ.hom
  have q : u.hom (e (Nets.pi.pure _ s)) = T.mul fun i => ⟨_, ((T.get i).mem (curry a i) (curry c i) (x i) (y i) (s i)).2⟩ :=
    (congrArg _ (eq ▸ (T.factors b).entry_pure s)).trans
      (map_noncommProd _ _ (fun i _ j _ z => commute_of_disjoint (Twin.act_mem ..) (Twin.act_mem ..) (T.disjoint z)) u.hom)
  simp only [p, q, g, h, ← map_mul]
  exact ⟨congrArg _ (funext fun i => Subtype.ext ((T.get i).comm (m i) ..).1), congrArg _ (funext fun i => Subtype.ext ((T.get i).comm (m i) ..).2)⟩

abbrev action : Action R.nets.degrees (R.coords ·) (IntegralOperators K₁) := (T.factors b).action

theorem comm : (R.action.map τ.hom).Commutes ((T.action b).map u.hom) T.g ∧ ((T.action b).map u.hom).Commutes (R.action.map τ.hom) T.h :=
  ⟨fun _ _ _ m x y => (T.entry_comm b m x y).1, fun _ _ _ m x y => (T.entry_comm b m x y).2⟩

theorem _root_.SteinbergForms.Lifting.Field.small_only {ρ : Action R.nets.degrees (R.coords ·) (IntegralOperators K₁)} :
    ρ.Small (Scheme.parts fun c => (R.cuts c).only (b c)) ↔ ρ.Small (Scheme.parts R.cuts) := by
  have e c : ((R.cuts c).only (b c)).ϖ = (R.cuts c).ϖ := by cases b c <;> rfl
  simp only [Action.Small, Nets.pi.parts_ϖ, e]

variable {l : Filter I} {P : I → Family K ι} {Q : I → Family K₁ ι}

theorem hasPart (i : ∀ i d, Iso (T.g d) (T.h d) (τ.emb (P i d)) (u.emb (Q i d))) (h : (T.action b).HasPart (Scheme.total fun c => (R.cuts c).only (b c)) l Q x) :
    R.action.HasPart (Scheme.total fun c => (R.cuts c).only (b c)) l P x :=
  have k m := ((Action.stable_map u).2 (h.1 m)).embeds (T.comm b).2 fun d => And.symm (i m d)
  h.transfer (Scheme.isLong_total _) T.rat.some R.rat.some ((small_only b).2 R.small) (k · |>.1) fun m => ((k m).2.embeds (T.comm b).1 (i m)).1

end IsomorphicFactorData

theorem Factors.num_number [Fintype ι] [DecidableEq ι] {R : Factors n K ι} {l : Filter I} {Z Q} {x : (ι → Bool) → ℝ}
    (h : ∀ b, R.Num (Scheme.total fun c => (R.cuts c).only (b c)) l Z Q (x b)) :
    R.Num (Scheme.number R.cuts) l Z Q (∑ b, (∏ c, if b c then 1 else -1) * x b) := by
  obtain ⟨D, E, deep, -⟩ := exists_deep R.nets (R.coords ·) R.rat.some
  have k {P} {x : (ι → Bool) → ℝ} (h : ∀ b, R.action.HasPart (Scheme.total fun c => (R.cuts c).only (b c)) l P (x b)) :
      R.action.HasPart (Scheme.number R.cuts) l P (∑ b, (∏ c, if b c then 1 else -1) * x b) :=
    have t b := (Action.has_iff R.rat.some (Scheme.isLong_total _) deep (h b).2.small).1 (h b).2
    ⟨(h ⊤).1, (Action.has_iff R.rat.some (Scheme.isLong_number _) deep fun _ => R.small.restrict _).2
      ⟨fun _ => (R.small.restrict _).tors (deep.torsion _), (t ⊤).2, by
        simpa only [Scheme.number] using tendsto_finsetSum univ fun b _ => (t b).3.const_mul (∏ c, if b c then 1 else -1)⟩⟩
  choose y z a b e using h
  exact ⟨_, _, k a, k b, by simp only [e, mul_sub, sum_sub_distrib]⟩

def Matches {α β : Type} (r : α → β → Prop) (s : Finset α) (t : Finset β) : Prop := (∀ a ∈ s, ∃ b ∈ t, r a b) ∧ ∀ b ∈ t, ∃ a ∈ s, r a b

open scoped Classical
variable [Countable I] (𝒰 : Ultrafilter I)

theorem Matches.spec {g h : _ → IntegralOperators K'} {W : I → Family K κ} {W₁ : I → Family K₁ κ} {s t}
    (m : Matches (fun P Q => ∀ i d, Iso (g d) (h d) (τ.emb ((W ⊓ P) i d)) (u.emb ((W₁ ⊓ Q) i d))) s t) :
    (∀ i d, Iso (g d) (h d) (τ.emb (s.sup (W ⊓ ·) i d)) (u.emb (t.sup (W₁ ⊓ ·) i d))) ∧
      (Distributes ((limit 𝒰 W ⊓ ·) '' (limit 𝒰 '' (s : Set (I → Family K κ)))) → Distributes ((limit 𝒰 W₁ ⊓ ·) '' (limit 𝒰 '' (t : Set (I → Family K₁ κ))))) := by
  let L : Sublattice ((I → Family K κ) × (I → Family K₁ κ)) := ⟨{p | ∀ i d, Iso (g d) (h d) (τ.emb (p.1 i d)) (u.emb (p.2 i d))},
    fun _ a _ b i d => by simpa using (a i d).sup (b i d), fun _ a _ b i d => by simpa using (a i d).inf (b i d)⟩
  refine ⟨?_, fun ⟨D, le, dist⟩ => ?_⟩
  · have : ({p ∈ s ×ˢ t | (W ⊓ p.1, W₁ ⊓ p.2) ∈ L}.sup fun p => (W ⊓ p.1, W₁ ⊓ p.2)) ∈ L :=
      sup_induction (fun _ _ => by simpa using Iso.bot) (fun _ a _ => L.sup_mem a) fun _ m => (mem_filter.1 m).2
    change (s.sup (W ⊓ ·), t.sup (W₁ ⊓ ·)) ∈ L
    convert this using 1
    refine eq_of_forall_ge_iff fun p => ?_
    rw [Finset.sup_le_iff]; simp only [Prod.le_def, Finset.sup_le_iff, mem_filter, mem_product]
    exact ⟨fun h _ m => ⟨h.1 _ m.1.1, h.2 _ m.1.2⟩, fun h => ⟨fun a x => (m.1 a x).elim fun b y => (h (a, b) ⟨⟨x, y.1⟩, y.2⟩).1,
      fun b y => (m.2 b y).elim fun a x => (h (a, b) ⟨⟨x.1, y⟩, x.2⟩).2⟩⟩
  have rank {p} (m : p ∈ L) d : rk (limit 𝒰 p.1 d) = rk (limit 𝒰 p.2 d) :=
    tendsto_nhds_unique ((tendsto_rk_ultralimit 𝒰 _).congr fun i => by simpa using (m i d).rk_eq) (tendsto_rk_ultralimit 𝒰 _)
  refine ⟨(L ⊓ D.comap ((limit 𝒰).comp .fst)).map ((limit 𝒰).comp .snd), ?_, ?_⟩
  · rintro _ ⟨_, ⟨Q, y, rfl⟩, rfl⟩
    obtain ⟨P, x, k⟩ := m.2 Q y
    exact ⟨(W ⊓ P, W₁ ⊓ Q), ⟨k, le ⟨_, ⟨P, x, rfl⟩, (InfHomClass.map_inf (limit 𝒰) ..).symm⟩⟩, InfHomClass.map_inf (limit 𝒰) ..⟩
  rintro _ ⟨p, a, rfl⟩ _ ⟨q, b, rfl⟩ _ ⟨r, c, rfl⟩
  refine funext fun d => (eq_of_le_of_rk_le le_inf_sup ?_).symm
  have x := rank (L.inf_mem a.1 (L.sup_mem b.1 c.1)) d
  have y := rank (L.sup_mem (L.inf_mem a.1 b.1) (L.inf_mem a.1 c.1)) d
  simp only [Prod.fst_inf, Prod.fst_sup, Prod.snd_inf, Prod.snd_sup, InfHomClass.map_inf, SupHomClass.map_sup] at x y
  exact (x.symm.trans ((congrArg (rk <| · d) (dist _ a.2 _ b.2 _ c.2)).trans y)).le

end SteinbergForms.Lifting.Field
