import Gln.GaussianModel.SteinbergForms.Lifting.AbsoluteField.FlatPaths
import Gln.GaussianModel.SteinbergForms.Descent.Classes.Main

noncomputable section

namespace SteinbergForms.Lifting.Field
open Finset GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass MeasureTheory Descent Cyc SteinbergForms.Legs
open RankTwoForms (ValuedField IsScalingEmbedding)

abbrev ArmOnVariety {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P : Type} [MulAction G P] (_ : Variety Ω G P) := Arm Ω G P

variable [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] {C : TrueCover O} [C.Large] {E K : Lin} [Tensor E] [Complete E] [IsRich E] {𝔰 : Scope C E}
  {𝓜 : SteinbergForms.Model 𝔰} {e : 𝔾c → ℝ} (B : Basis 𝓜 e) [Tensor K] [ValuedField K] (i : SitedFieldEmbedding B.K K)

structure IsRow {Ω : Lin} [Tensor Ω] [Complete Ω] (c : SitedFieldEmbedding B.k Ω) (σ : ℕ → SitedFieldEmbedding B.K Ω) : Prop where
  fst_eq (r : ℕ) {ι : Type} [Finite ι] (A : B.K₁.Sub ι) : σ r (B.second.const A) = σ 0 (B.second.const A)
  fst_base {ι : Type} [Finite ι] {A : O.L.Sub ι} : Neutral A → σ 0 (B.legs.fst A) = c (B.first.base A)
  generic : GenericOver C.N c.range ((σ 0).compPartialFieldEmb B.legs.fst)
  successive : Successive C.N fun r => (σ r).compPartialFieldEmb B.legs.snd

variable {B} in
theorem isRow_comp {Ω N : Lin} [Tensor Ω] [Complete Ω] [Tensor N] [Complete N] {c : SitedFieldEmbedding B.k Ω} {σ} (f : SitedFieldEmbedding Ω N) :
    (IsRow B (f.comp c) fun r => f.comp ((σ : ℕ → _) r)) ↔ IsRow B c σ := by
  have k {l l'} {ξ : PartialFieldEmb C.N.field Ω} (e : SubField.image f l = l') : GenericOver C.N l' (f.compPartialFieldEmb ξ) ↔ GenericOver C.N l ξ := e ▸
    ⟨fun h _ _ _ X z a m => by simpa only [SitedFieldEmbedding.compPartialFieldEmb_apply, ← Hom.map_inf, Emb.rk_eq] using h z a (X := f X) ⟨X, m, rfl⟩,
      fun h _ _ _ _ z a ⟨_, m, e⟩ => by simpa only [← e, SitedFieldEmbedding.compPartialFieldEmb_apply, ← Hom.map_inf, Emb.rk_eq] using h z a m⟩
  have gc : GaloisConnection (SubField.image f) (SubField.preimage f) := fun _ _ => ⟨fun h _ _ _ m => h ⟨_, m, rfl⟩, fun h _ _ _ ⟨_, m, e⟩ => e ▸ h m⟩
  have next (ξ : ℕ → PartialFieldEmb C.N.field Ω) : (Successive C.N fun r => f.compPartialFieldEmb (ξ r)) ↔ Successive C.N ξ := forall_congr' fun r => k <| gc.l_iSup₂.trans <|
    iSup_congr fun q => iSup_congr fun _ => le_antisymm (by rintro ι _ _ ⟨_, ⟨X, m, rfl⟩, d⟩; exact ⟨X, m, d⟩) fun _ _ _ ⟨X, m, e⟩ => ⟨_, ⟨X, m, rfl⟩, e⟩
  have first := k (ξ := (σ 0).compPartialFieldEmb B.legs.fst) (l := c.range) (l' := (f.comp c).range)
    (le_antisymm (by rintro ι _ _ ⟨_, ⟨X, m, rfl⟩, d⟩; exact ⟨X, m, d⟩) fun _ _ _ ⟨X, m, e⟩ => ⟨_, ⟨X, m, rfl⟩, e⟩)
  specialize next fun r => (σ r).compPartialFieldEmb B.legs.snd
  exact ⟨fun h => ⟨fun r _ _ m => f.eq_iff.1 (h.1 r m), fun m => f.eq_iff.1 (h.2 m), first.1 h.3, next.1 h.4⟩,
    fun h => ⟨fun r _ _ m => congrArg (f ·) (h.1 r m), fun m => congrArg (f ·) (h.2 m), first.2 h.3, next.2 h.4⟩⟩

structure Grid where
  Ω : Lin
  [tensor : Tensor Ω]
  [valued : ValuedField Ω]
  emb : ℕ → SitedFieldEmbedding K Ω
  const : SitedFieldEmbedding B.k Ω
  scales (r : ℕ) : IsScalingEmbedding (emb r) 1
  flat : ValuedFlat const ⊤
  trivialValuation : IsTrivialValuationOn const
  isRow : IsRow B const fun r => (emb r).comp i

attribute [instance] Grid.tensor Grid.valued

instance : GaussianFoundations.Unbounded (B.𝒰 : Filter ℕ) := ⟨id, B.le_atTop⟩

abbrev ground {K : Lin} [Tensor K] (i : SitedFieldEmbedding B.K K) : PartialFieldEmb 𝓜.v.const K := i.compPartialFieldEmb (atLegs 𝓜 B.legs)

variable {n : ℕ} [NeZero n] {κ : Type} [Countable κ] (R : Factors n K κ) (w : κ → ℝ) (v : ℝ)

structure Terms {K : Lin} [Tensor K] [Complete K] (i : SitedFieldEmbedding B.K K) (V : Set Site) extends Cyc (FieldUltrapower B.𝒰 K) 𝓜.v.toGround where
  term : ℕ → K.Sub Unit
  size : ℝ
  isBundle : toCyc.IsBundle ((udiag B.𝒰 K).compPartialFieldEmb (ground B i)) size
  ultralimitTermEq : ulim B.𝒰 term = rel
  valid (m : ℕ) : (toCyc.at' (term m)).Valid V

structure LiftedFrameLongPath extends toArm : ArmOnVariety 𝓜.S (ℕ → Family K κ) where
  own : Set Site
  sound : toArm.Sound B.𝒰 R w (ground B i) own v
  flat : toArm.IsFlat B.𝒰 (ground B i)
  long : 2 * 𝔾c.m < path.length

variable {B i R w v} {V : Set Site}

abbrev Terms.IsFlat (y : Terms B i V) (a : ArmOnVariety 𝓜.S (ℕ → Family K κ)) (v : ℝ) : Prop := a.IsFlatOn B.𝒰 (ground B i) (threshold 𝓜.S v a.path.length y.size) y.toCyc

abbrev LiftedFrameLongPath.Meets (a : LiftedFrameLongPath B i R w v) (y : Terms B i V) (x : ℝ) : Prop := a.toArm.MeetsTo B.𝒰 R w (ground B i) e (threshold 𝓜.S v a.path.length y.size) y.toCyc y.term x
abbrev LiftedFrameLongPath.Pairs (a b : LiftedFrameLongPath B i R w v) (x : ℝ) : Prop := Arm.PairsTo B.𝒰 R w (ground B i) a.toArm b.toArm e (threshold₂ 𝓜.S v a.path.length b.path.length) x

def Grid.row (Γ : Grid B i) {N : Lin} [Tensor N] [Complete N] (σ : SitedFieldEmbedding Γ.Ω N) (h : Absolute (σ.comp Γ.const)) : Row N C.N B.first.base :=
  have k := (isRow_comp σ).2 Γ.isRow
  ⟨_, h, fun r => B.legs.map (σ.comp ((Γ.emb r).comp i)), fun r => congrArg (SitedFieldEmbedding.compPartialFieldEmb · B.first.old)
    (SitedFieldEmbedding.ext fun _ _ => k.1 r : (σ.comp ((Γ.emb r).comp i)).comp B.second.const = (σ.comp ((Γ.emb 0).comp i)).comp B.second.const), k.2, k.3, k.4⟩

variable [𝓜.S.Smooth]

theorem kunneth_sum {N : Lin} [Tensor N] [Complete N] [IsRich N] (ρ : Row N C.N B.first.base) (symm : ∀ g, e g⁻¹ = e g) {ι : Type} [Fintype ι] [Nonempty ι]
    {z z' : ι → ℕ → Cyc N 𝓜.v.toGround} {y : Fin B.r → ℕ → Cyc N 𝓜.v.toGround}
    (p : ∀ k, Steady 𝓜 ρ.legs (z k)) (q : ∀ k, Steady 𝓜 ρ.legs (z' k)) (s : ∀ k, Steady 𝓜 ρ.legs (y k))
    {c c' : ι → ℝ} {x} {u v : _ → ℝ} (gram : ∀ r a b, pair (atLegs 𝓜 (ρ.legs r)) e (y a r) (y b r) = B.matrix a b)
    (left : ∀ r a, ∑ k, c k * pair (atLegs 𝓜 (ρ.legs r)) e (z k r) (y a r) = u a) (right : ∀ r a, ∑ k, c' k * pair (atLegs 𝓜 (ρ.legs r)) e (z' k r) (y a r) = v a)
    (both : ∀ r, ∑ k, ∑ l, c k * c' l * pair (atLegs 𝓜 (ρ.legs r)) e (z k r) (z' l r) = x) : x = ∑ a, ∑ b, u a * B.matrix⁻¹ a b * v b := by
  classical
  obtain ⟨o⟩ := ‹Nonempty ι›
  suffices h : OnRow 𝓜 e B.first.base fun a b : Option (Fin B.r) => a.elim (b.elim x u) fun a => b.elim (v a) (B.matrix a) from
    B.kunneth (u := some) (v := some) h (fun _ _ => rfl) none none
  refine ⟨N, inferInstance, inferInstance, inferInstance, ρ, ι, inferInstance, fun a => a.elim z fun a _ => y a, fun a => a.elim z' fun a _ => y a,
    fun a => a.elim c fun _ k => if k = o then 1 else 0, fun a => a.elim c' fun _ k => if k = o then 1 else 0, ?_, ?_, ?_⟩
  · rintro (_ | a) k; exacts [p k, s a]
  · rintro (_ | a) k; exacts [q k, s a]
  intro r
  have comm k a : pair (atLegs 𝓜 (ρ.legs r)) e (z' k r) (y a r) = pair (atLegs 𝓜 (ρ.legs r)) e (y a r) (z' k r) := pair_comm symm
  specialize gram r; specialize left r; specialize right r; specialize both r
  generalize pair (atLegs 𝓜 (ρ.legs r)) e = f at *
  generalize B.matrix = m at *
  simp only [comm] at right
  rintro (_ | a) (_ | b)
  exacts [both, by simpa using left b, by simpa using right a, by simpa using gram a b]

theorem Grid.kunneth (Γ : Grid B i) (int : Integrable e) (symm : ∀ g, e g⁻¹ = e g) (reg : R.Regular (B.𝒰 : Filter ℕ) w) (pos : ∀ c, 0 < w c)
    (count : V.Countable) (plain : R.Plain V)
    {y : Fin B.r → Terms B i V} (basis : ∀ c, (y c).toCyc = (B.y c).map (.uprod B.𝒰 fun _ => i)) {α : Type} [Countable α] (a : α → LiftedFrameLongPath B i R w v)
    (off : ∀ s, Disjoint ((a s).own ∪ (a s).sites) V) (flat : ∀ s c, (y c).IsFlat (a s).toArm v) :
    ∃ z : α → Fin B.r → ℝ, (∀ s c, (a s).Meets (y c) (z s c)) ∧
      (∀ s (y' : Terms B i V), y'.IsFlat (a s).toArm v →
        (a s).Meets y' (∑ c, ∑ d, z s c * B.matrix⁻¹ c d * pair ((udiag B.𝒰 K).compPartialFieldEmb (ground B i)) e y'.toCyc (y d).toCyc)) ∧
      ∀ s t, Disjoint ((a s).own ∪ (a s).sites) ((a t).own ∪ (a t).sites) → (a s).IsFlat₂ B.𝒰 (ground B i) (a t).toArm →
        (a s).Pairs (a t) (∑ c, ∑ d, z s c * B.matrix⁻¹ c d * z t d) := by
  obtain ⟨N, _, _, _, σ, Z, abs, z, d, legs⟩ := exists_legs (j := ground B i) Γ.scales Γ.flat Γ.trivialValuation reg pos
    (count.union (Set.countable_iUnion fun s => Cycle.countable_sitesOf ((a s).stop :: (a s).path)))
      fun c => (plain c).union_left (Set.disjoint_iUnion_left.2 fun s => (a s).sound.plain c)
  rw [Set.disjoint_union_right, Set.disjoint_iUnion_right] at d
  obtain ⟨ρ, L⟩ : ∃ ρ : Row N C.N B.first.base, ∀ r, Nonempty (Leg B.𝒰 R w (ground B i) Z (atLegs 𝓜 (ρ.legs r))) := ⟨Γ.row σ abs, fun r => legs r _
    (agrees_legs (𝓜 := 𝓜) (l := B.legs) (l' := (Γ.row σ abs).legs r) (σ.comp ((Γ.emb r).comp i)) fun _ _ _ _ => ⟨rfl, rfl⟩)⟩
  replace L r := (L r).some
  have X r : 𝓜.v.toGround.Over (atLegs 𝓜 (ρ.legs r)) := Classical.arbitrary _
  have agrees r : Agrees ((udiag B.𝒰 K).compPartialFieldEmb (ground B i)) (L r).emb (atLegs 𝓜 (ρ.legs r)) := fun _ _ _ => (L r).agrees
  have steady (y : Terms B i V) : Steady 𝓜 ρ.legs fun r => y.map (L r).emb := ⟨_, _, _, fun r => ⟨rfl, rfl, y.isBundle.map (agrees r)⟩⟩
  have same r (y y' : Terms B i V) : pair (atLegs 𝓜 (ρ.legs r)) e (y.map (L r).emb) (y'.map (L r).emb) = pair ((udiag B.𝒰 K).compPartialFieldEmb (ground B i)) e y.toCyc y'.toCyc :=
    (y.isBundle.mono (le_max_left _ y'.size)).pair_map (y'.isBundle.mono (le_max_right ..)) (agrees r)
  have gram r c d : pair (atLegs 𝓜 (ρ.legs r)) e ((y c).map (L r).emb) ((y d).map (L r).emb) = B.matrix c d := by
    rw [same, basis, basis]; exact (B.isBundle c).pair_map (B.isBundle d) fun _ _ _ _ => by simp
  have parts s r {V} := (a s).sound.exists_parts reg (a s).long z (a s).flat (d.2 s) (L r) (X r) (V := V)
  have move r {U W} (h : Disjoint U W) := Set.disjoint_image_of_injective (L r).site.injective h
  have free r s : Disjoint ((L r).site '' ((a s).own ∪ (a s).sites)) V := (move r (off s)).mono_right ((L r).image_eq d.1).ge
  have meets {r s P W} (p : ((a s).map (L r).Φ).Parts (X r) P W (partSize 𝓜.S v (a s).path.length)) sub (k : Disjoint W V) (y : Terms B i V) (f : y.IsFlat (a s).toArm v) :
      (a s).Meets y (∑ k, (a s).coef k * pair (atLegs 𝓜 (ρ.legs r)) e (P k) (y.map (L r).emb)) :=
    (a s).sound.meetsTo reg (L r) (d.2 s) (a s).long (X r) z int p sub (y.isBundle.map (agrees r)) y.ultralimitTermEq y.valid count plain d.1 k (le_max_right ..) f
  have unique {s} {y : Terms B i V} {u v} (h : (a s).Meets y u) (k : (a s).Meets y v) : u = v := h.unique k fun _ _ _ _ ⟨_, _, _, a, b, e⟩ ⟨_, _, _, c, d, k⟩ =>
    mul_left_cancel₀ y.frame.unit_pos.ne' (by rw [e, k, ← (L 0).rk_eq a, ← (L 0).rk_eq b, ← (L 0).rk_eq c, ← (L 0).rk_eq d])
  have shape {s} {P : ℕ → _} {W : ℕ → _} (p : ∀ r, ((a s).map (L r).Φ).Parts (X r) (P r) (W r) (partSize 𝓜.S v (a s).path.length)) k : Steady 𝓜 ρ.legs (P · k) :=
    ⟨(a s).last.frame (), (a s).last.cell (), _, fun r => ⟨(p r).frame k, (p r).cell k, (p r).isBundle k⟩⟩
  choose P W sub apart p using fun s r => parts s r count (free r s)
  obtain ⟨u, first⟩ : ∃ u : α → _ → ℝ, ∀ s c, (a s).Meets (y c) (u s c) := ⟨_, fun s c => meets (p s 0) (sub ..) (apart ..) (y c) (flat s c)⟩
  refine ⟨u, first, fun s y' f => ?_, fun s t k f => ?_⟩
  · have m r := meets (p s r) (sub ..) (apart ..)
    rw [← kunneth_sum ρ symm (shape (p s)) (fun _ => steady y') (steady <| y ·) (c' := fun k => if k = 0 then 1 else 0) gram (fun r c => unique (m r _ (flat s c)) (first s c))
      (by simp [same]) fun r => .trans (by simp) (unique (m r y' f) (m 0 y' f))]
    exact m 0 y' f
  choose P W sub apart p using fun r => parts s r (count.union (((a t).sound.countable.union (Cycle.countable_sitesOf _)).image _))
    ((free r s).union_right (move r k))
  simp only [Set.disjoint_union_right] at apart
  choose Q W' sub' apart' q using fun r => parts t r (count.union (p r).countable) ((free r t).union_right (apart r).2.symm)
  simp only [Set.disjoint_union_right] at apart'
  have m r := (a s).sound.pairsTo reg (L r) (d.2 s) (a s).long (X r) z int (p r) (sub r) (a t).sound (d.2 t) (a t).long (q r) (sub' r) (apart' r).2.symm le_rfl (f _)
  rw [← kunneth_sum ρ symm (shape p) (shape q) (steady <| y ·) gram (fun r c => unique (meets (p r) (sub r) (apart r).1 _ (flat s c)) (first s c))
    (fun r c => unique (meets (q r) (sub' r) (apart' r).1 _ (flat t c)) (first t c)) fun r => (m r).unique (m 0) fun _ _ _ _ ⟨_, _, _, a, b, e⟩ ⟨_, _, _, c, d, k⟩ => by
      rw [e, k, ← (L 0).rk_eq a, ← (L 0).rk_eq b, ← (L 0).rk_eq c, ← (L 0).rk_eq d]]
  exact m 0

end SteinbergForms.Lifting.Field
