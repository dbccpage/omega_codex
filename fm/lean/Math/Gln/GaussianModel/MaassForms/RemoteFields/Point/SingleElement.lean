import Gln.GaussianModel.MaassForms.RemoteFields.Degeneration
import Gln.GaussianModel.MaassForms.RemoteFields.Point.JointDegeneration
import Gln.GaussianModel.MaassForms.RemoteFields.Point.Stacks
import Gln.GaussianModel.MaassForms.RichFields.ExactIsomorphism
import Gln.GaussianModel.Foundations.Nullstellensatz.Flat.Main
import Gln.GaussianModel.Foundations.Nullstellensatz.Spins.Power

noncomputable section
namespace Maass.Remote
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Lin.Sub Equiv Set Filter Topology
variable {k K L Ω : Lin} [Tensor k] [Tensor K] [Tensor L] [Tensor Ω] {I ι κ : Type} [Finite ι] [Finite κ] {R : Set Site}
  {e : SitedFieldEmbedding K L} {j : SitedFieldEmbedding L Ω} (U : Spectator K R)

theorem FlatPair.comm_apply (A : FlatPair e) (X : K.Sub ι) : A.τ (A.F.j X) = A.M.j (e X) := congr($A.comm X)

abbrev FlatPair.uprod (𝒰 : Ultrafilter I) (A : I → FlatPair e) : FlatPair e where
  F := ⟨FieldUltraproduct 𝒰 fun i => (A i).F.Ω, .ulim 𝒰 fun i => (A i).F.j⟩
  M := ⟨FieldUltraproduct 𝒰 fun i => (A i).M.Ω, .ulim 𝒰 fun i => (A i).M.j⟩
  τ := .uprod 𝒰 fun i => (A i).τ
  flat := FlatTheory.ultra _ fun i => (A i).flat
  comm := SitedFieldEmbedding.ext fun _ _ X => by simp [FlatPair.comm_apply]

theorem times_apply_le [Complete L] {y z : RankOneConstantFlag L} (hy : IsWeight y) (hz : z.LawSupportedIn (Icc 0 1)) (t) : times y z t ≤ y t := by
  refine times_le hy ⟨1, hz⟩ (fun a a0 b _ => ?_) t
  rcases le_or_gt b 1 with l | l
  · exact inf_le_left.trans (y.antitone (mul_le_of_le_one_right a0 l))
  · simp [(GaussianFoundations.Flag.lawSupportedIn_Icc_iff.1 hz).2 b l]

theorem IsStack.exists_stack {P : Spins} {A : FlatPair e} {ρ : RankOneConstantFlag A.F.Ω} {s} (h : IsStack P s ρ) (d : Disjoint R (P.sites univ)) :
    ∃ x, On (R ∪ P.sites {0}) x ∧ rk x = s ∧ U.Stacks A.F.j x ∧ ∀ Z, On Rᶜ Z → A.test P ρ 2 Z ≤ rk (A.τ x ⊓ P.copy 1 (A.τ x) ⊓ A.M.j Z) := by
  have off (B) : Disjoint R (P.sites B) := d.mono_right (P.sites_mono (subset_univ _))
  have w : IsWeight ρ := ⟨1, h.scoresIn⟩
  have uni := U.uniform.image A.F.j.toEmb
  have a := Label.hasIntegral_flag fun t => (U.on_image A.F.j).off (On.compl (h.on t) (off _))
  have b := Label.hasIntegral_flag fun t => (U.on_image A.F.j).off (On.compl (P.on_statePower w h.on 2 t) (off _))
  have a' := a.copy (P.move (swap 0 1))
  rw [U.image_perm _ fun s m => P.move_fix_compl (A := univ) (by simp) s (disjoint_left.1 d m)] at a'
  refine ⟨_, a.mem (On.closed _) (fun V => On.inl (U.on_image _ V)) fun t => On.inr (h.on t), (uni.rk_eq_mean a h.scoresIn).trans h.mean,
    ⟨_, ρ.antitone, fun t => On.compl (h.on t) (off _), a⟩, fun Z z => ?_⟩
  have l := A.τ.mono <| b.le (a.inf a') fun t => by
    rw [P.statePower_succ, P.statePower_one w]
    have sc : (img (P.copy 1) ρ).LawSupportedIn (Icc 0 1) := h.scoresIn.map _
    refine le_inf (times_apply_le w sc t) ?_
    rw [times_comm w ⟨1, sc⟩]; simpa using times_apply_le ⟨1, sc⟩ h.scoresIn t
  rw [Hom.map_inf, SitedFieldEmbedding.map_perm] at l
  grw [← l, FlatPair.test, ← P.img_statePower w]
  have sc : (P.statePower ρ 2).LawSupportedIn (Icc 0 1) := by simpa using P.lawSupportedIn_statePower h.scoresIn le_rfl 2
  generalize P.statePower ρ 2 = y at b sc
  have k : ((U.u.image A.F.j.toEmb).image A.τ.toEmb).HasIntegral (img A.τ.toEmb y) _ := (b.image A.τ).congr (by simp)
  rw [(uni.image A.τ.toEmb).rk_inf_eq_meanOn k (sc.map _) (Label.In.off (S := R) (fun V => A.τ.on (U.on_image A.F.j V)) (A.M.j.on z))]

theorem NearlyFlat.exists_square {P : Spins} {x} (h : NearlyFlat e j P x) (o : On (P.sites {0}) x) (d : Disjoint R (P.sites univ)) :
    ∃ (A : FlatPair e) (x' : _), On (R ∪ P.sites {0}) x' ∧ rk x' = rk x ∧ U.Stacks A.F.j x' ∧
      Below j A.M.j R (x ⊓ P.copy 1 x) (A.τ x' ⊓ P.copy 1 (A.τ x')) := by
  classical
  let T := {Z : L.Sub Unit // On (P.sites (Ici 2))ᶜ Z}
  choose A ρ s t using fun i : Finset T × ℕ => h 2 i.1 (·.1.1) (·.1.2) (1 / (i.2 + 1)) (by positivity)
  choose y oy r st l using fun i => (s i).exists_stack U d
  obtain ⟨𝒰, u⟩ := Ultrafilter.exists_le (atTop ×ˢ atTop : Filter (Finset T × ℕ))
  have := HasLim.of_on (U.countable.union (P.countable_sites _)) oy
  have o' := on_ultralimit (𝒰 := 𝒰) (.of_forall oy)
  refine ⟨.uprod 𝒰 A, ulim 𝒰 y, o', rk_ultralimit_eq (by simp [r]), .ulim 𝒰 st, fun Z z => ?_⟩
  obtain ⟨g, V, f, -, -, v, q⟩ := exists_perm_fresh (U.countable.union (P.countable_sites (Iio 2))) (P.countable_sites (Ici 2)) Z
  replace q := On.compl q (((d.symm.mono_left (P.sites_mono (subset_univ _))).union_right (P.disjoint_sites (by simp))).union_right v)
  have key {N : Lin} [Tensor N] (σ : SitedFieldEmbedding L N) {x} (o : On (R ∪ P.sites {0}) x) : rk (x ⊓ P.copy 1 x ⊓ σ Z) = rk (x ⊓ P.copy 1 x ⊓ σ (perm g Z)) := by
    have o₁ := On.copy o fun s m => P.move_fix_compl (π := swap 0 1) (A := univ) (by simp) s (disjoint_left.1 d m)
    rw [P.image_move] at o₁
    rw [← (perm g).rk_eq, Hom.map_inf, σ.map_perm, On.fixed (Class.inf _ (On.mono o ?_) (On.mono o₁ ?_)) f] <;> gcongr <;> simp
  rw [key j (On.inr o), key _ (SitedFieldEmbedding.on _ o')]
  have lim := tendsto_rk_ultralimit 𝒰 fun i => (A i).τ (y i) ⊓ P.copy 1 ((A i).τ (y i)) ⊓ (A i).M.j (perm g Z)
  rw [ultralimit_inf, ultralimit_inf, ultralimit_perm, ← SitedFieldEmbedding.uprod_ultralimit] at lim
  refine (sub_zero _).ge.trans (le_of_tendsto_of_tendsto ((tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_snd.mono_left u)).const_sub _) lim ?_)
  filter_upwards [(tendsto_fst.mono_left u).eventually_ge_atTop {⟨_, q⟩}] with i m
  simpa [P.power_succ] using (t i ⟨_, Finset.singleton_subset_iff.1 m⟩).trans (l i _ (off_perm z fun s m => f s (.inl m)))

variable (j) in
structure Degen (A : FlatPair e) (X : Ω.Sub ι) (X' : A.F.Ω.Sub ι) : Prop where
  rk_eq : rk X' = rk X
  stack : U.Stacks A.F.j X'
  joint : Joint j A.M.j R X (A.τ X')

variable [Complete K] [IsRich K]

theorem exists_packing_of_base [Nonempty ι] (c : R.Countable) {E : K.Sub Unit} (o : On Rᶜ E) (r : Nat.card ι * rk E = 1) :
    ∃ Φ : K.Sub (ι ⊕ Unit), IsPacking Φ ∧ On Rᶜ Φ ∧ packBase Φ = E := by
  obtain ⟨Φ, -, h⟩ := rich_top.exists_graphIso (E' := ⊥) (E := E.pow ι) (F' := ⊥) (F := (⊤ : K.Sub Unit)) trivial trivial trivial trivial bot_le bot_le
    (by simpa [rk_bot] using r)
  have p : IsPacking Φ := by
    refine ⟨⟨E, h.source⟩, h.target, ?_, ?_⟩ <;> rw [← rk_eq_zero]
    · have := rk_map_fst_add Φ; rw [h.slack, rk_bot] at this; linarith [rk_exact .fst Φ]
    · have := rk_map_snd_add Φ; rw [h.kernel, rk_bot] at this; linarith [rk_exact .snd Φ]
  obtain ⟨g, f, q⟩ := exists_perm_off c o Φ
  refine ⟨_, p.perm g, q, ?_⟩
  rw [← Hom.map_packBase, show packBase Φ = E by rw [packBase, h.source]; ext; simp, f]

theorem exists_degen [Complete L] [IsRich L] {c : SitedFieldEmbedding k Ω} {b : SitedFieldEmbedding K k} (same : HasNoNewConstants b) (comm : c.comp b = j.comp e)
    (h : ∀ (P : Spins) (Y), On (P.sites {0}) Y → NearlyFlat e j P (c Y)) [Complete k] {X : k.Sub ι} (o : On Rᶜ X) :
    ∃ (A : FlatPair e) (X' : _), Degen j U A (c (X.prod (⊤ : k.Sub Unit))) X' := by
  have cR := U.countable
  have cb {ι : Type} [Finite ι] (Z : K.Sub ι) : c (b Z) = j (e Z) := congr($comm Z)
  set Y := X.prod (⊤ : k.Sub Unit)
  obtain ⟨T, cT, oT⟩ := exists_on Y
  obtain ⟨Φ, p, -, q⟩ := (rich_top (Ω := K)).ample.exists_packing (ι ⊕ Unit) (cR.union cT)
  have oΦ : On Rᶜ Φ := On.mono q (by simp)
  have ind : Indep Y (b Φ) := On.indep_compl oT (b.on (On.mono q (by simp)))
  have pos : (0 : ℝ) < Nat.card (ι ⊕ Unit) := by exact_mod_cast Nat.card_pos
  obtain ⟨Ψ, p', oΨ, base⟩ := exists_packing_of_base (ι := ι ⊕ Unit) (E := pack Φ (.prod ⊥ ⊤)) cR (Class.pack _ oΦ (by in_class)) <| by
    rw [p.rk_pack (On.indep_compl (by in_class) q), mul_div_cancel₀ _ pos.ne']; simp [rk_bot]
  set x := pack (b Φ) Y
  obtain ⟨S₁, l₁, c₁, o₁⟩ := On.exists_countable (X := x) (Class.pack _ (b.on oΦ) (Class.prod _ o (Class.top _)))
  obtain ⟨S₂, l₂, c₂, o₂⟩ := On.exists_countable oΨ
  obtain ⟨P, s, d⟩ := exists_spins (c₁.union c₂) cR
  have ox : On (P.sites {0}) x := s ▸ On.inl o₁
  have d₀ : Disjoint R (P.sites {0}) := s ▸ subset_compl_iff_disjoint_left.1 (union_subset l₁ l₂)
  replace d : Disjoint R (P.sites univ) := (d₀.union_right d).mono_right (P.sites_union .. ▸ P.sites_mono fun n _ => by grind)
  obtain ⟨A, x', o', r, st, l⟩ := (h P x ox).exists_square U (c.on ox) d
  have w : old j.range (c x) := auxiliaryOperator_mono (comm ▸ (SitedFieldEmbedding.range_le _).2 fun _ _ Z => j.range_self _) (same.range_le_of_hasNoNewConstants c (c.range_self x))
  have J := Joint.of_square l cR (P.countable_sites _) d₀ (fun s m => P.move_fix_compl (A := univ) (by simp) s (disjoint_left.1 d m))
    (P.image_move .. ▸ P.disjoint_sites (by simp)) (c.on ox) (A.τ.on o') (by simpa using r) w (p'.hom e.toHom) (e.on (s ▸ On.inr o₂)) <| by
      rw [← Hom.map_packBase, base, ← cb]
      exact c.mono (by rw [Hom.map_pack]; exact pack_mono fun v m => by simp_all [Y])
  have oa := Class.packAlong (κ := ι ⊕ Unit) _ oΦ
  have pe := p.hom e.toHom
  let X' := pack (A.F.j (packAlong (ι ⊕ Unit) Φ)) ((unpack (A.F.j Φ) x').left (ι ⊕ Unit))
  replace J : Joint j A.M.j R (c Y) (A.τ X') := by
    have := ((J.relImage (Class.relSymm _ (e.on oΦ)) pe.packs.relSymm_comap_inl).left cR (ι ⊕ Unit)).relImage
      (Class.packAlong _ (e.on oΦ)) (pe.along (ι ⊕ Unit)).comap_inl
    have pb := p.hom b.toHom
    have back : pack (packAlong _ (b Φ)) ((unpack (b Φ) x).left _) = Y := by
      rw [pb.packs.unpack_pack]; conv_rhs => rw [← pb.pack_left ind, ← (pb.along _).pack_inf_base]
      congr 1; ext; simp only [mem_left, Lin.Sub.mem_inf, Lin.Sub.mem_pow, forall_and, Prod.forall]; exact and_congr_right' forall_comm
    rw [← back]; simpa only [X', pack_eq_relImage, unpack_eq_relImage, Hom.map_relImage, Hom.map_relSymm, Hom.map_packAlong, Lax.map_left, cb,
      A.comm_apply] using this
  refine ⟨A, X', le_antisymm ?_ (by simpa only [Emb.rk_eq] using J.both.below.rk_le), ?_, J⟩
  · have pF := p.hom A.F.j.toHom
    rw [← (pF.along _).rk_unpack]; unfold X'
    grw [Hom.map_packAlong, (pF.along _).unpack_pack, inf_le_left, rk_left, pF.packs.rk_unpack, r, c.rk_eq, c.rk_eq, (p.hom b.toHom).rk_pack ind,
      mul_div_cancel₀ _ pos.ne']
  · simpa only [X', pack_eq_relImage, unpack_eq_relImage] using ((st.relImage (Class.relSymm _ (A.F.j.on oΦ))).left _).relImage (A.F.j.on oa)

end Maass.Remote
