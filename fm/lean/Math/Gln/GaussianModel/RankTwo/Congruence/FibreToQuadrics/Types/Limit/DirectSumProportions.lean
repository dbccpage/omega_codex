import Gln.GaussianModel.RankTwo.Descent.Modules.LatticeReduction
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.CommutationWithReduction
import Gln.GaussianModel.Foundations.Sites.Packing
import Gln.GaussianModel.RankTwo.SecondReduction.TwoPrimes.ValuationExtension.Retraction

noncomputable section
namespace RankTwoForms.Congruence.Limit
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Lin.Sub

variable {ι κ P P' : Type} [Finite ι] [Finite κ] {T : Set Site} {θ : ℝ}

section
variable {k k' : Lin} [Sited k] [Sited k'] (x : Galois.Point k k') {Ψ : k.Sub (ι ⊕ κ)} {Q : k.Sub Unit} (h : Packs Ψ Q)
include h

theorem packs_point (keep : ∀ {μ : Type} [Finite μ] (f : Mat _ μ), rk (Ψ.map f) ≤ rk ((x Ψ).map f)) : Packs (x Ψ) (x Q) := by
  have e {μ : Type} [Finite μ] (f : Mat _ μ) := x.map_map_of_rk f (keep f)
  have i {μ : Type} [Finite μ] (f : Mat _ μ) := dist_eq_zero.1 ((x.dist_inf_ker f Ψ).trans ((x.testLoss_eq_zero ..).2 (e f)))
  refine ⟨fun a => ?_, fun b => ?_, fun {a b} m => ?_⟩
  · exact mem_map_fst.symm.trans (by rw [← e, h.map_fst, Lax.map_pow])
  · exact mem_map_snd.1 (by rw [← e, h.map_snd, Lax.map_top]; trivial)
  have : Ψ ⊓ ker .fst = Ψ ⊓ ker .snd := by
    ext u; exact and_congr_right fun m => show u ∈ ker .fst ↔ u ∈ ker .snd by
      simpa [funext_iff] using h.zero_iff (x := u ∘ .inl) (y := u ∘ .inr) (by simpa using m)
  simpa [m] using SetLike.ext_iff.1 ((i .fst).symm.trans ((congrArg _ this).trans (i .snd))) (Sum.elim a b)

theorem point_unpack {Q'} (h' : Packs (x Ψ) Q') (Y) : x (unpack Ψ Y) = unpack (x Ψ) (x Y) := by
  have e {L : Lin} (Ψ : L.Sub (ι ⊕ κ)) Y : unpack Ψ Y = Ψ.relSymm.relImage Y := by ext; simp [mem_unpack, Lin.Sub.Rel]
  refine x.eq_of_ge ?_ (by simp [h.rk_unpack, h'.rk_unpack])
  rw [e, e, ← x.map_relSymm]
  refine x.relImage_le (by simp [← relPreimage_top, relImage_top, h.map_snd]) ?_
  rw [← relImage_bot, x.map_relSymm, ← e, h'.unpack_bot]; simp

end

variable {k K : Lin} [Tensor k] [Tensor K] [ValuedField K]

theorem excMod_mem (θ) (X Y : K.Sub ι) : excMod θ X Y ∈ Set.Icc (0 : ℝ) (Nat.card ι) := by
  obtain p | p := lt_or_ge 0 θ
  · exact ⟨excMod_nonneg _ _ p.le, (excMod_le_rk _ _ p).trans (rk_le_card _)⟩
  simp [excMod, len_of_le (le_sup_of_le_right (a := sub Y) ((lat_le_ball X).trans (ball_le_ball p)))]

@[scoped fun_prop] theorem bdd_excMod' (θ) (X Y : P → K.Sub ι) : Bdd fun z => excMod θ (X z) (Y z) :=
  ⟨_, fun _ => (abs_of_nonneg (excMod_mem ..).1).trans_le (excMod_mem ..).2⟩

variable {k' : Lin} [Tensor k'] {σ : SitedFieldEmbedding k k'} {U : Set Site} (s : Retraction σ U)

theorem pack_retract {Ψ : k.Sub (ι ⊕ κ)} {Q} {J : k'.Sub ι} (h : Packs Ψ Q) (o : On Uᶜ Ψ) (q : On Uᶜ Q) (j : On Uᶜ J) (i : Indep J (σ Q)) :
    pack Ψ (s J) ≤ s (pack (σ Ψ) J) := by
  have q' := σ.on (Class.pow _ (κ := ι) q)
  have le := s.relImage_le (σ.on o) (Class.inf _ j q') (by rw [← σ.map_map, h.map_fst]; exact inf_le_right) (by rw [s.fixes o, ← σ.map_comap, σ.rk_eq])
  rw [s.fixes o, s.map_inf_of_rk j q' (by rw [s.fixes (Class.pow _ q)]; simp [rk_inf_pow i, rk_inf_pow (s.indep j q i), s.rk_eq j]), s.fixes (Class.pow _ q)] at le
  have e {L : Lin} (Ψ : L.Sub (ι ⊕ κ)) X : Ψ.relImage X = pack Ψ X := by ext; simp [mem_pack, Lin.Sub.Rel]
  rw [e, e] at le
  refine le_trans (fun u m => ?_) (le.trans (s.mono (Class.pack _ (σ.on o) (Class.inf _ j q')) (Class.pack _ (σ.on o) j) (pack_mono inf_le_left)))
  obtain ⟨v, a, b⟩ := mem_pack.1 m
  exact mem_pack.2 ⟨v, ⟨a, (h.source v).1 ⟨_, b⟩⟩, b⟩

variable (y : Galois.Point k K) (p : 0 < θ)
include p

theorem excMod_le_pack {Ψ : k.Sub (ι ⊕ Unit)} {Q J B} (h : Packs Ψ Q) (keep : ∀ {μ : Type} [Finite μ] (f : Mat _ μ), rk (Ψ.map f) ≤ test θ f (y Ψ))
    (o : On Tᶜ Ψ) (q : On Tᶜ Q) (j : On T J) (b : On T B) : excMod θ (y J) (B.pow ι) * rk Q ≤ excMod θ (y (pack Ψ J)) B := by
  have h₁ := packs_point y h fun f => (keep f).trans (test_le_rk_map _ _ p)
  have h₂ : Packs (redMod θ (y Ψ)) _ := packs_point ((redMod θ).comp y) h fun f => (keep f).trans (test_eq_rk _ _ p).le
  have q' := (redMod θ).on (y.on q)
  have i := On.indep ((redMod θ).on (y.on j)) q' disjoint_compl_right
  have e : redMod θ (y (J ⊓ Q.pow ι)) = redMod θ (y J) ⊓ redMod θ (y (Q.pow ι)) := ((redMod θ).comp y).map_inf_of_rk <| by
    simp [Descent.flat_redMod θ _ i, rk_inf_pow (On.indep j q disjoint_compl_right)]
  rw [excMod_eq_excess _ _ p, excMod_eq_excess _ _ p, ← h₂.exc_unpack_unpack, ← point_unpack _ h₁ h₂, ← point_unpack _ h₁ h₂, ← point_unpack _ h h₁, h.unpack_pack, e]
  conv_rhs => rw [← pow_unit B, ← h₁.pack_pow (On.indep (y.on o) b disjoint_compl_left), h₁.unpack_pack]
  refine le_trans (le_of_eq ?_) (excess_mono₃ le_rfl (Lax.mono _ inf_le_left))
  simp only [Lax.map_pow]
  rw [(Descent.flat_redMod θ _).excess_inf_pow i (On.indep (Class.pow _ ((redMod θ).on b)) q' disjoint_compl_right)]; simp

theorem share_pow {L : Lin} [World L] [Nonempty ι] (x : Galois.Point L k) {w : Weight P} {γ : Weight P'} {B : P → K.Sub Unit} {A : P' → k'.Sub Unit}
    (keep : ∀ ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (f : Mat ι κ) X, GaussianFoundations.Neutral X → test θ f (y (x X)) = rk (X.map f))
    (c : T.Countable) (b : ∀ z, On T (B z)) (a : ∀ z, On T (A z)) 
    (h : ∀ J, On Uᶜ J → (w fun z => excMod θ (y (s J)) (B z)) ≤ γ fun z => exc J (A z)) (J : k'.Sub ι) (off : On Uᶜ J) :
    (w fun z => excMod θ (y (s J)) ((B z).pow ι)) ≤ γ fun z => exc J ((A z).pow ι) := by
  obtain ⟨R, r, j⟩ := exists_on J
  obtain ⟨Φ, f, d, t, o⟩ := exists_fresh_packing L ι (c.union (r.union s.countable))
  have n : GaussianFoundations.Neutral Φ := ⟨d, t⟩
  have e := packs_point x f.packs fun f => (keep f Φ n).ge.trans ((test_le_rk_map _ _ p).trans ((rk_mono (y.map_le ..)).trans (y.rk_eq _).le))
  have q := x.on (Class.packBase _ o)
  have u : On Uᶜ Φ := On.mono o fun _ n m => n (.inr (.inr m))
  have e' := packs_point σ.toPoint e fun f => by simp [← Hom.map_map]
  have i := On.indep (On.inr (On.inl j)) (σ.on q) disjoint_compl_right
  refine le_of_mul_le_mul_right (a := rk (x (packBase Φ))) ?_ (by simp [f.rk_base])
  rw [← w.mul_const, ← γ.mul_const]
  refine le_trans (w.mono' (by fun_prop) (by fun_prop) fun z => (excMod_le_pack y p e
    (fun f => (rk_mono (x.map_le ..)).trans ((x.rk_eq _).trans (keep f Φ n).symm).le) (x.on o) q (On.inr (s.on off j)) (On.inl (b z))).trans
    (excMod_le_excMod p le_rfl (y.mono (pack_retract s e (x.on u) (x.on (Class.packBase _ u)) off i)) le_rfl))
    ((h _ (Class.pack _ (σ.on (x.on u)) off)).trans (γ.congr fun z => ?_).le)
  replace e' : Packs (σ (x Φ)) (σ (x (packBase Φ))) := e'
  rw [← σ.rk_eq, ← e'.excess_pack_eq_mul_rank i (On.indep (Class.pow _ (On.inl (a z))) (σ.on q) disjoint_compl_right),
    e'.pack_pow (On.indep (σ.on (x.on o)) (On.inl (a z)) disjoint_compl_left), pow_unit]

end RankTwoForms.Congruence.Limit
