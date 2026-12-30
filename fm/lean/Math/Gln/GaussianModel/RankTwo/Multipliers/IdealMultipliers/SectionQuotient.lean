import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.SubsheafClassRules
import Gln.GaussianModel.MaassForms.AnchoredMultipliers.Sheaves.Subsystems
import Gln.GaussianModel.MaassForms.RichFields.ExactIsomorphism
import Gln.GaussianModel.MaassForms.Variety.Hull.Basic
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Basic

noncomputable section
namespace RankTwoForms.Label
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass Lin.Sub Hulls Surf
open Anchored (apply_mem_pow)

section
variable {Ω : Lin} [Tensor Ω] {k : SubField Ω} {ι κ : Type} [Finite ι] [Finite κ] {Z N A B M : Ω.Sub Unit} {σ σ' : Ω.Map Unit κ}

structure IsSection (Z N A : Ω.Sub Unit) (σ : Ω.Map Unit κ) : Prop where
  mem (x) : σ x ∈ Z.pow κ
  le : Z ≤ N
  inj {x} : σ x ∈ A.pow κ → x = 0
  surj {v} : v ∈ N.pow κ → ∃ x, v - σ x ∈ A.pow κ

theorem exists_isSection [Complete Ω] (r : k.Rich) (z : k Z) (a : Nullstellensatz.Constants.old k A) (l : Z ≤ N) (g : N ≤ Z ⊔ A)
    (one : Nat.card κ * exc N A = 1) : ∃ σ : Ω.Map Unit κ, k.HasMap σ ∧ IsSection Z N A σ := by
  obtain ⟨C, c, le, d, s, e⟩ := r.exists_compl_in a z
  have : exc Z A = exc N A := by simp only [exc]; rw [le_antisymm (sup_le_sup_right l A) (sup_le g le_sup_right)]
  obtain ⟨σ, m, ker, ran⟩ := r.exists_map (ι := Unit) k.bot (k.pow (κ := κ) c) (by simp [e, this, one])
  have mem (x) : σ x ∈ C.pow κ := ran ▸ Lin.Map.mem_image.2 ⟨x, mem_top, rfl⟩
  refine ⟨σ, m, fun x => mem_pow.2 fun i => le (mem_pow.1 (mem x) i), l, fun {x} h => ?_, fun {v} h => ?_⟩
  · have : σ x ∈ (A ⊓ C).pow κ := mem_pow.2 fun i => ⟨mem_pow.1 h i, mem_pow.1 (mem x) i⟩
    rw [← mem_bot, ← ker, Lin.Map.mem_preimage]
    simpa [d] using this
  · have : N ≤ C ⊔ A := g.trans (sup_le (s ▸ sup_le (inf_le_left.trans le_sup_right) le_sup_left) le_sup_right)
    have : v ∈ (C ⊔ A).pow κ := mem_pow.2 fun i => this (mem_pow.1 h i)
    rw [Lin.Sub.pow_sup, ← ran] at this
    obtain ⟨_, h', b, hb, rfl⟩ := mem_sup.1 this
    obtain ⟨x, -, rfl⟩ := Lin.Map.mem_image.1 h'
    exact ⟨x, by rwa [add_sub_cancel_left]⟩

theorem IsSection.exists_ratio {Z'} (s : IsSection Z N A σ) (s' : IsSection Z' N A σ') :
    ∃ φ : (Op Ω)ˣ, φ.1.graph = (σ.copair (-σ')).preimage (A.pow κ) := by
  have rel (x y) : ((σ.copair (-σ')).preimage (A.pow κ)).Rel x y ↔ σ x - σ' y ∈ A.pow κ := by
    simp [-mem_pow, Lin.Sub.Rel, sub_eq_add_neg]
  have mem {Z σ} (s : IsSection (κ := κ) Z N A σ) (x) : σ x ∈ N.pow κ := mem_pow.2 fun i => s.le (mem_pow.1 (s.mem x) i)
  obtain ⟨φ, e⟩ := (Op.exists_graph (Γ := (σ.copair (-σ')).preimage (A.pow κ))).2
    ⟨top_unique fun x _ => mem_map_fst.2 (by simpa only [rel] using s'.surj (mem s x)),
      bot_unique fun y h => mem_bot.2 (s'.inj (by simpa [-mem_pow] using (rel _ _).1 (mem_comap_inr.1 h)))⟩
  simp only [← e, Op.rel_graph] at rel
  refine ⟨(Op.isUnit_iff_bijective.2 ⟨fun x y h => ?_, fun y => ?_⟩).unit, e⟩
  · have := sub_mem ((rel (fun _ => x) fun _ => φ y).1 h) ((rel (fun _ => y) fun _ => φ y).1 rfl)
    rw [sub_sub_sub_cancel_right, ← map_sub] at this
    exact congrFun (sub_eq_zero.1 (s.inj this)) ()
  · obtain ⟨x, h⟩ := s.surj (mem s' fun _ => y)
    exact ⟨x (), (rel x fun _ => y).2 (by simpa [-mem_pow] using neg_mem h)⟩

theorem rawHull_preimage_pow {τ : Ω.Map ι κ} {X : Ω.Sub ι} {Λ : ℝ} (t : k.HasMap τ) (l : 0 ≤ Λ) (p : 0 < Nat.card κ) (h : X ≤ τ.preimage (N.pow κ)) :
    rawHull k Λ X (τ.preimage (A.pow κ)) ≤ Nat.card κ * rawHull k Λ N A := by
  rw [← div_le_iff₀' (by positivity)]
  refine le_rawHull fun K c => (div_le_iff₀' (by positivity)).2 ?_
  grw [rawHull_le l (t.preimage (k.pow c)), h, τ.excess_preimage_le₄, τ.excess_preimage_le₄]
  simp only [exc, ← Lin.Sub.pow_sup, rk_pow]
  linarith

end

variable {k : Lin} [Tensor k] [Complete k] {S : Surf k} {N A : (Fun k).Sub Unit}

theorem poles_preimage_pow {ι : Type} [Finite ι] {m : ℕ} {τ : (Fun k).Map ι (Fin m × Unit)} {X} (t : S.V.const.HasMap τ) (x : S.V.const X)
    (a : S.V.Subsheaf (N ⊓ A)) (h : X ≤ τ.preimage (N.pow _)) :
    S.V.Subsheaf (X ⊓ τ.preimage (A.pow _)) ∧ S.poles (X ⊓ τ.preimage (A.pow _)) ≼ (m : ℝ) • S.poles (N ⊓ A) := by
  have e : X ⊓ τ.preimage (A.pow _) = X ⊓ τ.graph.relSymm.relImage (.pi fun _ : Fin m => N ⊓ A) := by
    ext v
    refine and_congr_right fun m => ?_
    have := h m
    simp_all [Unique.forall_iff (α := Unit)]
  have p : S.V.Subsheaf (.pi fun _ : Fin m => N ⊓ A) := Class.pi _ fun _ => a
  have q := Class.relImage _ (subsheaf_const (Class.relSymm _ t)) p
  rw [e]
  refine ⟨Class.inf _ (subsheaf_const x) q, (poles_inf_le (subsheaf_const x) q).trans ?_⟩
  rw [poles_const x, zero_add]
  refine (poles_relImage (Class.relSymm _ t) p).trans (.of_eq ?_)
  simp [poles_pi fun _ : Fin m => a, Nat.cast_smul_eq_nsmul]

structure IsRatio (S : Surf k) (R : Set Site) (Z Z' N A : (Fun k).Sub Unit) (φ : (Op (Fun k))ˣ) : Prop where
  subsheaf : S.V.Subsheaf φ.1.graph
  on : On R φ.1.graph
  poles {I I' B : (Fun k).Sub Unit} : S.V.const I → S.V.const I' → On Rᶜ I → On Rᶜ I' → On Rᶜ B → letI Y := (Z ⊓ I ⊔ Z' ⊓ I') ⊓ (A ⊔ B)
    S.V.Subsheaf Y → exc N A • S.poles (I.prod I' ⊓ (φ.1.graph ⊔ Lin.Sub.prod ⊥ B)) ≼ S.poles Y
  hull {M B : (Fun k).Sub Unit} {Λ} : S.V.const M → On Rᶜ M → On Rᶜ B → 0 ≤ Λ →
    exc N A * rawHull S.V.const Λ (M.pow _) (B.pow _ ⊔ φ.1.graph) ≤ rawHull S.V.const Λ (N ⊓ M) (A ⊔ B)

theorem exists_isRatio {Z Z' : (Fun k).Sub Unit} (w : S.Fixed (sys N A)) (z : S.V.const Z) (z' : S.V.const Z') (l : Z ≤ N) (l' : Z' ≤ N)
    (g : N ≤ Z ⊔ A) (g' : N ≤ Z' ⊔ A) : ∃ φ, ∀ᶠ R in Site.large, IsRatio S R Z Z' N A φ := by
  obtain ⟨n, a, pos, sub⟩ := fixed_sys.1 w
  obtain ⟨T, t, oN, oA, oZ, oZ'⟩ := Site.exists_large ((eventually_on N).and ((eventually_on A).and ((eventually_on Z).and (eventually_on Z'))))
  obtain ⟨m, big⟩ := exists_nat_gt (exc N A)⁻¹
  have m0 : (0 : ℝ) < m := (inv_pos.2 pos).trans big
  obtain ⟨Q, q, oQ, rQ⟩ := S.rich.ample.exists_rk t (t := (exc N A)⁻¹ / m) (by positivity) ((div_le_one m0).2 big.le)
  have one : exc N A * (m * rk Q) = 1 := by rw [rQ]; field_simp
  have sec {Z} (z : S.V.const Z) (l : Z ≤ N) (g : N ≤ Z ⊔ A) (o : On T Z) :=
    exists_isSection (κ := Fin m × Unit) S.rich (Class.inf _ z q) (Nullstellensatz.Constants.le_baseConstants_of_swaps S.V.swaps a) (inf_le_inf_right Q l)
      (by grw [g, Indep.sup_inf (by sites) (by sites), inf_le_left (a := A)]) (by simp [excess_inf_eq_mul_rk₂ oN oA oQ]; linarith)
  obtain ⟨σ, c, s⟩ := sec z l g oZ
  obtain ⟨σ', c', s'⟩ := sec z' l' g' oZ'
  obtain ⟨φ, e⟩ := s.exists_ratio s'
  have ct : S.V.const.HasMap (σ.copair (-σ')) := c.copair c'.neg
  use φ
  filter_upwards [Site.eventually_subset t, eventually_on Q, eventually_on σ.graph, eventually_on σ'.graph] with R sT oR o o'
  have ot : (On R).HasMap (σ.copair (-σ')) := Class.HasMap.copair o (Class.HasMap.neg o')
  have into {I I' : (Fun k).Sub Unit} (i : On Rᶜ I) (i' : On Rᶜ I') : I.prod I' ≤ (σ.copair (-σ')).preimage (((Z ⊓ I ⊔ Z' ⊓ I') ⊓ Q).pow _) := by
    intro v h
    have x := mem_pow.1 (apply_mem_pow (f := σ) (x := fun i => v (.inl i)) (On.indep_compl o i) (mem_pow.2 fun _ => (mem_prod.1 h).1))
    have x' := mem_pow.1 (apply_mem_pow (f := σ') (x := fun i => v (.inr i)) (On.indep_compl o' i') (mem_pow.2 fun _ => (mem_prod.1 h).2))
    rw [Lin.Map.mem_preimage, Lin.Map.copair_apply, Lin.Map.neg_apply]
    exact add_mem (mem_pow.2 fun j => ⟨le_sup_left (a := Z ⊓ I) ⟨(mem_pow.1 (s.mem _) j).1, x j⟩, (mem_pow.1 (s.mem _) j).2⟩)
      (neg_mem (mem_pow.2 fun j => ⟨le_sup_right (b := Z' ⊓ I') ⟨(mem_pow.1 (s'.mem _) j).1, x' j⟩, (mem_pow.1 (s'.mem _) j).2⟩))
  generalize σ.copair (-σ') = τ at *
  have all {M : (Fun k).Sub Unit} (i : On Rᶜ M) : M.pow _ ≤ τ.preimage ((N ⊓ M ⊓ Q).pow _) := fun v h =>
    Lin.Map.mem_preimage.2 <| mem_pow.2 fun j => inf_le_inf_right Q (sup_le (inf_le_inf_right M l) (inf_le_inf_right M l'))
      (mem_pow.1 (Lin.Map.mem_preimage.1 (into i i (mem_prod.2 ⟨mem_pow.1 h (.inl ()), mem_pow.1 h (.inr ())⟩))) j)
  have back {B : (Fun k).Sub Unit} (b : On Rᶜ B) : τ.preimage ((A ⊔ B).pow _) = φ.1.graph ⊔ B.pow _ := by
    rw [Lin.Sub.pow_sup, Anchored.preimage_sup_pow (On.indep_compl ot b) (by sites), e]
  have more {Y B : (Fun k).Sub Unit} (h : S.V.Subsheaf (Y ⊓ B)) : S.V.Subsheaf (Y ⊓ Q ⊓ B) := inf_right_comm Y .. ▸ Class.inf _ h (subsheaf_const q)
  have oQ' : On (R \ T) Q := On.inter oR oQ
  have d : Disjoint (R \ T) T := Set.disjoint_sdiff_left
  have d' : Disjoint (R \ T) Rᶜ := disjoint_compl_right.mono_left Set.sdiff_subset
  refine ⟨?_, e ▸ ot.preimage (by sites), fun {I I' B} i i' oI oI' oB y => ?_, fun {M B Λ} cM oM oB p => ?_⟩
  · simpa [e] using (poles_preimage_pow ct (Class.pow _ (Class.top _)) (more (Y := N ⊓ ⊤) (by simpa)) (all (Class.top _))).1
  · have : φ.1.graph ⊔ Lin.Sub.prod ⊥ B = φ.1.graph ⊔ B.pow _ := by
      refine le_antisymm (sup_le_sup_left (fun v h => ?_) _) (sup_le le_sup_left fun v h => ?_)
      · exact mem_pow.2 (Sum.forall.2 ⟨fun _ => bot_le (a := B) (mem_prod.1 h).1, fun _ => (mem_prod.1 h).2⟩)
      let f : (Fun k).Map Unit Unit := ⟨fun x _ => φ.1 (x ()), φ.1.graph, by simp [funext_iff, Unique.forall_iff]⟩
      have : f.graph = φ.1.graph := rel_ext fun x y => by rw [Lin.Map.rel_graph, Op.rel_graph]; exact ⟨(congrFun · ()), fun h => funext fun _ => h⟩
      have b := mem_pow.1 (apply_mem_pow (f := f) (On.indep_compl (this ▸ e ▸ ot.preimage (by sites)) oB) (mem_pow.2 fun _ => mem_pow.1 h (.inl ()))) ()
      exact mem_sup.2 ⟨_, (Op.rel_graph (v := fun _ => v (.inl ())) (w := fun _ => _)).2 rfl, Sum.elim 0 (_ - _),
        mem_prod.2 ⟨zero_mem _, sub_mem (mem_pow.1 h (.inr ())) b⟩, by ext (_ | _); exacts [add_zero _, add_sub_cancel ..]⟩
    rw [this, ← back oB]
    refine ((poles_preimage_pow ct (Class.prod _ i i') (more y) (into oI oI')).2.smul pos.le).trans (.of_eq ?_)
    rw [inf_right_comm, poles_inf_const y q (On.indep (S := (R \ T)ᶜ) (by sites) oQ' disjoint_compl_left), smul_smul, smul_smul, mul_assoc, one, one_smul]
  · rw [sup_comm, ← back oB]
    grw [rawHull_preimage_pow ct p (by simpa using m0) (all oM), unnormalisedHull_inf_const (S := (R \ T)ᶜ) S.rich p (Class.inf _ n cM) q (by sites) (by sites) (by simpa)]
    simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_unique, mul_one]
    exact le_of_eq (by linear_combination rawHull S.V.const Λ (N ⊓ M) (A ⊔ B) * one)

end RankTwoForms.Label
