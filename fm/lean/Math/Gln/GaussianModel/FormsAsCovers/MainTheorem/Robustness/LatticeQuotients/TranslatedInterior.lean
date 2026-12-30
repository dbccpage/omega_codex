import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.LatticeQuotients.RowLimits

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Middle
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit FormsAsCovers.Blur.ModuleRanks Topology Submodule FormsAsCovers.Summit.Robustness.Bridge MulOpposite
open GaussianFoundations.TestsBoundedBy (even odd)
open Grand.Variety (Consts ev od late)
open QuaternionForms (move lies_move)
open Set (Icc)
open scoped ENNReal NNReal Grand.Volume
variable {P : Type} [Divisors P] {d N k l l' ν : ℕ} {X : Summit.Model P d} {a t t' w : ℚ}

theorem _root_.FormsAsCovers.Summit.Robustness.Chart.Fits.single {R Λ V : Type} [Blur.Sections R] [Ring Λ] [AddCommGroup V] [Module Λ V] {C : Chart R k} {A : Ambient R Λ}
    {ψ : _ → A.Γ w →ₗ[Λ] V} {p} (h : C.Fits t ψ p) : (C.graph ψ t).range ⊓ comap (.fst ..) ⊥ ≤ ⊥ := by
  rintro _ ⟨⟨ξ, rfl⟩, z⟩
  replace z : ∑ i, ψ i (ξ i) = 0 := by simpa using z
  simp [z, h.eq (ξ := ξ) (ζ := 0) (by simpa)]

theorem _root_.FormsAsCovers.Summit.Robustness.Bridge.Shadow.IsUltralimitOf.single {I M M' : Type} {R V V' : I → Type} [∀ q, Ring (R q)] {T : Bridge.Limit R} [∀ q, AddCommGroup (V q)]
    [∀ q, Module (R q) (V q)] [∀ q, AddCommGroup (V' q)] [∀ q, Module (R q) (V' q)] [AddCommGroup M] [Module (∀ q, R q) M] [AddCommGroup M'] [Module (∀ q, R q) M']
    {S : Shadow M T V} {S' : Shadow M' T V'} {U A} (h : (S.prod S').IsUltralimitOf U A) (le : A ⊓ comap (.fst ..) ⊥ ≤ ⊥) : T.len (fun q => U q ⊓ comap (.fst ..) ⊥) (fun _ => ⊥) = 0 :=
  ((h.inf_comap (Shadow.fst ..) (U' := fun _ => ⊥) (X' := ⊥) ⟨T.len_of_le fun _ => bot_le, .of_eq (by simp)⟩).len
    ⟨T.len_of_le fun _ => bot_le, .of_eq (by simp)⟩).symm.trans (T.G.eq_zero le)

theorem odd_ne (s t : Site) : odd s ≠ even t := fun e => Variety.disjoint_halves.notMem_of_mem_left ⟨t, rfl⟩ ⟨s, e⟩

theorem zone_apart {T : Set Site} (h : ∀ s, even (even (even s)) ∉ T) : Disjoint zone (even '' T) := Set.disjoint_left.2 <| by
  rintro _ (⟨s, rfl⟩ | ⟨_, ⟨_, ⟨_, ⟨s, rfl⟩, rfl⟩, rfl⟩, rfl⟩) ⟨t, m, e⟩; exacts [odd_ne _ _ e.symm, h s (even.injective e ▸ m)]

theorem y_frames {K k : Type} [OpField K] [OpField k] [Consts K X.self.Fn] {S : Diagonal.Pairing X} [Consts k S.Φ] (F : Lifted K k S) {D C A v s}
    (m : v ∈ (F.whole.plain F.gens D).bimodule.tamed C A) (lies : ∀ φ ∈ C, Lies (even.trans even '' (even '' (even '' .range odd))) φ) (on : Lies zone s) :
    S.y s • v = op (S.onSeed s) • v := by
  have seed := lies_move (even.trans even) (S.ι.lies_iff.2 on)
  rw [move_trans] at seed
  let W := AddMonoidHom.eqLocus (DistribSMul.toAddMonoidHom S.U (S.y s)) (DistribSMul.toAddMonoidHom S.U (op (S.onSeed s)))
  have left {z T u} (l : Lies T z) (off : ∀ s, even (even (even s)) ∉ T) (m : S.y s • u = op (S.onSeed s) • u) : F.ρ (F.x (ev z)) u ∈ W := by
    change S.y s • F.ρ _ u = op (S.onSeed s) • F.ρ _ u
    rw [← (F.ρ _).map_smul (op _), ← m, F.eq, F.eq, smul_smul, smul_smul]
    exact congrArg (· • u) ((S.y.lies_iff.2 on).apart (S.x.lies_iff.2 (lies_move even l)) (zone_apart off)).commute.eq
  have right {φ : S.Φ} {u T} (l : Lies T φ) (apart : Disjoint (even.trans even '' zone) T) (m : S.y s • u = op (S.onSeed s) • u) : op φ • u ∈ W := by
    change S.y s • op φ • u = op (S.onSeed s) • op φ • u
    rw [smul_comm, m, smul_smul, smul_smul, ← op_mul, ← op_mul]; exact congrArg (op · • u) (seed.apart l apart).commute.eq
  refine (AddSubgroup.closure_le W).2 ?_ m
  rintro _ ⟨z, -, u, ⟨m, -⟩, φ, i, rfl⟩
  refine right (lies φ i) ((Set.disjoint_image_iff (Function.Embedding.injective _)).2 (zone_apart (by simp [odd_ne])))
    (left (lies_move even (Variety.lies_range_odd_oddEmbedding _)) (by simp [odd_ne]) ((AddSubgroup.closure_le W).2 ?_ m))
  rintro _ ⟨z, -, u, m, b, off, rfl⟩
  exact right ((F.whole.j.comp F.small).lies_iff.2 off) (Set.disjoint_compl_right_iff_subset.2 (Set.image_mono
    ((zone_apart (by simp [odd_ne])).mono_right (Set.range_comp even odd).le).subset_compl_right)) (left (Variety.lies_range_odd_oddEmbedding _) (by simp [odd_ne]) (F.plain.y_smul _ u m))

theorem exists_aside {K F Λ M ι : Type} [OpField K] [OpField F] [Consts K F] [Variety.Serves K F] [Ring Λ] [AddCommGroup M] [Module Λ M] [Finite ι] (G : QuaternionForms.Gauge Λ)
    (ρ : F →+* Module.End Λ M) {T} (room : HasRoom T) {z : ι → F} (off : ∀ i, Lies Tᶜ (z i)) (y : F) : ∃ x, Lies Tᶜ x ∧ ‖x‖ = ‖y‖ ∧ ∀ U W : Submodule Λ M,
      (∀ c, U ≤ U.comap (ρ (Variety.emb K F c))) → (∀ c, W ≤ W.comap (ρ (Variety.emb K F c))) → letI V := U ⊔ ⨆ i, W.map (ρ (z i)); G V (ρ x).range ≤ G V (ρ y).range := by
  obtain ⟨J, room⟩ := room
  obtain ⟨A, out, cA, lz⟩ := (lies_pi.2 off).exists_countable
  obtain ⟨B, -, cB, ly⟩ := (Nominal.lies y).exists_countable
  obtain ⟨g, still, into⟩ := GaussianFoundations.Limit.exists_into cA cB (infinite_diff J cA)
  obtain ⟨θ, ⟨θ, rfl⟩, lies, conj⟩ := Variety.Serves.out (K := K) g A (fun _ => y) cA still
  refine ⟨g • y, (lies_image g ly).mono (into.trans (Set.union_subset (Set.inter_subset_right.trans out) (Set.range_subset_iff.2 room))), rank_smul .., fun U W u w =>
    le_trans ?_ (G.map_le (ρ (Variety.emb K F θ)) ..)⟩
  refine G.mono (sup_le (fun ξ m => ?_) (iSup_le fun i => ?_)) ?_
  · exact ⟨_, mem_sup_left (u θ.inv m), by simp [← Module.End.mul_apply, ← map_mul]⟩
  · rintro _ ⟨ξ, m, rfl⟩
    refine ⟨_, mem_sup_right (mem_iSup_of_mem i ⟨_, w θ.inv m, rfl⟩), ?_⟩
    simp only [← Module.End.mul_apply, ← map_mul ρ]
    rw [(((Variety.emb K F).lies_iff.2 lies).apart (lz.apply i) disjoint_compl_left).commute.left_comm, ← map_mul, θ.val_inv, map_one, mul_one]
  rw [← LinearMap.range_comp, ← Module.End.mul_eq_comp, ← map_mul, show Variety.emb K F θ * y = _ from conj 0, map_mul]; exact LinearMap.range_comp_le_range ..

theorem exists_common {I F β : Type} [OpField F] {l : Filter I} (y : β → I → F) (h : ∀ b, Filter.Tendsto (‖y b ·‖) l (𝓝 0)) (s : Finset β) :
    ∃ x : I → F, Filter.Tendsto (‖x ·‖) l (𝓝 0) ∧ ∀ b ∈ s, ∀ q, x q ∣ y b q := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨0, by simpa using tendsto_const_nhds, nofun⟩
  | cons b s _ k =>
    obtain ⟨x, null, k⟩ := k
    choose z u v le using fun q => Variety.exists_gcd (y b q) (x q)
    exact ⟨z, squeeze_zero (fun _ => norm_nonneg _) le (by simpa using (h b).add null), (Finset.forall_mem_cons ..).2 ⟨(Dvd.intro _ <| u ·), fun b m q => (Dvd.intro _ (v q)).trans (k b m q)⟩⟩

variable {Ω : Lin} [World Ω] [Arith Ω] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {c : Blur.ModuleRanks.Setup Ω n} {g : c.𝔾} [Consts (Legs c) X.self.Fn] {far : Bool} {E : Scene c X N far}
  {p : Range c} {K : ℝ≥0} {η₀ η δ : ℝ} {𝓐 : Finset (Op (Sht (matrices Ω) n))} {s : Scheme.Size k l l' p.𝓓} {Y : ShortPresentation p K η₀ 𝓐 s ν η} {D : Input E p.T p.m} (B : D.Built Y.slow s)

theorem cancel (j : ℕ) (x : ℝ≥0∞) : (j + 1) * (x / (j + 1)) = x := ENNReal.mul_div_cancel (by simp) (by simp)

theorem finite_span {G A 𝒮 R F Ω : Type} [AddCommGroup G] [Module ℝ G] [Ring A] [SetLike 𝒮 A] {𝒜 : G → 𝒮} [Ring R] [RamanujanBound.BigLength R] [Gauged R] [Ring F] {C : Carrier 𝒜 R F k}
    (h : ∀ r, (C.lat r).IsFinite) {U : Set (Row F k Ω)} (fin : U.Finite) {ω} : (C.span ω a U).IsFinite := fun g => by
  have := fin.fintype
  rw [Carrier.span, Sub.sum_row, iSup_subtype']
  exact ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 fun x _ => Sub.IsFinite.map (A := (C.lat x.1.src).twist (((a + x.1.deg : ℚ) : ℝ) • ω)) (fun _ => h _ _) (C.isMap_mat x.1.q) g)
    (QuaternionForms.Gauge.iSup_le_sum ..)

section
variable {Λ V : Type} [Ring Λ] [AddCommGroup V] [Module Λ V] {G : QuaternionForms.Gauge Λ} {A : Ambient c.R Λ} {Y : Scheme c.R k l}

theorem len_coeffs (I : Y.Input A t) {r} (e : s.index r = .gens) :
    G ((coeffs (((A.whole Y.ω).joint (I.line <| s.index ·)).side false) r).map ((A.Γ Y.ω).subtype.compLeft _)) ⊥ = G (Y.gens A) ⊥ := by
  rw [Ambient.coeffs_whole, e]
  refine ((congrArg _ (Submodule.map_bot _).symm).trans (G.map_eq (f := .pi (padded (LinearMap.proj (R := Λ) (φ := fun _ : Fin 1 => A.V)) : Fin (s.K + 1) → _))
    (fun _ _ e => funext fun i => Subsingleton.elim 0 i ▸ congrFun e 0) (pi .univ fun _ => Y.gens A) ⊥)).trans ?_
  rw [← pi_univ_bot, G.pi, Fin.sum_univ_one]

theorem left_gens {j} {C : Chart c.R j} {π T m δ} (ψ : Fin (j + 1) → A.Γ Y.ω →ₗ[Λ] V) (h : Mimics c Y C A G π T m δ t)
    (rels : Y.rels A π t ≤ (Y.rels A π (t + a)).comap (A.act (π t (t + a) (c.Θ a)))) (mul : π t (t + a) (c.Θ (t + a - t : ℚ) * 1) = π t (t + a) (c.Θ (t + a - t : ℚ)) * π t t 1)
    (few : ∀ s ∈ Y.few, s ∈ (sections c.R).sec (Y.ω - Y.e)) (U) :
    G (Chart.left ψ (A.im (π t (t + a) (c.Θ a)) (A.Γ Y.ω))) (Chart.left ψ (A.im (π t (t + a) (c.Θ a)) (Y.gens A)) ⊔ Chart.left ψ (Y.rels A π (t + a) ⊔ U)) ≤ (j + 1) * δ := by
  rw [add_sub_cancel_left, mul_one] at mul
  have e (U) : A.im (π t (t + a) (c.Θ a)) (A.im (π t t 1) U) = A.im (π t (t + a) (c.Θ a)) U :=
    (map_comp ..).symm.trans (congrArg (map · U) ((map_mul A.act ..).symm.trans (congrArg (A.act ·.1) mul.symm)))
  have := (G.map_le (A.act (π t (t + a) (c.Θ a))) ..).trans h.gens
  rw [Submodule.map_sup] at this; simp only [e] at this
  refine le_trans (G.anti_right (iSup_le fun i => ?_)) ((Chart.left_le ψ ..).trans (mul_le_mul_right this _))
  rintro _ ⟨ξ, m, rfl⟩
  obtain ⟨u, x, v, y, k⟩ := mem_sup.1 m
  have mem : u ∈ A.Γ Y.ω := map_le_iff_le_comap.2 (le_trans (iSup₂_le fun z m => map_le_iff_le_comap.2 (A.maps (shared_mem (few z m)))) (A.holds (π ..).2 _)) x
  exact mem_sup.2 ⟨_, mem_iSup_of_mem i ⟨⟨u, mem⟩, x, rfl⟩, _, mem_iSup_of_mem i ⟨ξ - ⟨u, mem⟩,
    mem_sup_left (Set.mem_of_eq_of_mem (sub_eq_of_eq_add' k.symm : ξ.1 - u = v) (map_le_iff_le_comap.2 rels y)), rfl⟩, by simp⟩
end

theorem exists_terms_off {F : Type} [OpField F] {T} (room : HasRoom T) {s : UltraPower F late} (off : Lies Tᶜ s) : ∃ z, UltraPower.mk late z = s ∧ ∀ i, Lies Tᶜ (z i) := by
  obtain ⟨J, eq⟩ := room.exists_range
  obtain ⟨s, rfl⟩ := Diagonal.True.exists_eq_move (eq ▸ off)
  obtain ⟨z, rfl⟩ := UltraPower.mk_surjective late s
  exact ⟨_, (Blur.Steady.move_mk ..).symm, fun i => (lies_move J (OpField.lies (z i))).mono (by simp [eq])⟩

theorem Input.full {m} (D : Input E a m) (t b q c) : D.row t b q ≤ (D.row t b q).comap (onValues E.S E.R D.V q (Variety.emb X.self.C _ c)) := fun ξ m => by
  obtain ⟨u, e⟩ := (E.F q.1).plain.consts.le ((E.F q.1).plain.onSeed_mem (ev (ev c)))
  refine mem_comap.2 (Set.mem_of_eq_of_mem (congrArg (· • ξ) (.trans ?_ e.symm)) ((D.based t b).1.full q ((OpField.lies u).mono (by simp)) ξ m))
  rw [Variety.map_ev, Variety.map_ev]; exact move_trans ..

theorem Input.x_frames {m μ J} (D : Input E a m) (F : E.Z.Framing (S := (E.F · |>.whole)) E.Q E.f E.clock (E.F · |>.gens) (fractions E.S E.𝓔) E.T 1 μ J) (le : t ≤ μ.τ) {q : E.I × ℕ} {z}
    (on : Lies zone z) (same : (E.S q.1).x z = (E.S q.1).y z) (l ξ) : (D.times q).x z ((D.times q).mul (F.v t q.1 l) ξ) = (D.times q).mul (F.v t q.1 l) ((E.S q.1).onSeed z • ξ) := by
  have key := y_frames (E.F q.1) (F.made t le q.1 l) (fun _ => And.right) on
  rw [← same, ← (E.F q.1).eq] at key
  exact ((D.times q).x_mul ..).symm.trans ((congrArg ((D.times q).mul · ξ) key).trans ((D.times q).mul_y ..))

namespace Framed
variable {𝓢 : Set (ℚ × c.R)} (F : Framed g E Y 𝓢)

set_option maxHeartbeats 800000

abbrev graph (t b) := (F.C.graph (A := D.ambient b) (F.ψ B t b) t).range

theorem fits (m : t ∈ Icc p.w p.τ) (b) : F.C.Fits (A := D.ambient b) t (F.ψ B t b) (F.μ.π t t 1) := (F.translatedInterior_comparison B b).fits F.ε ((F.works D b).mimics t m).1.source (m.2.trans F.has.top)

set_option maxHeartbeats 1600000 in
theorem exists_relation (le : t ≤ p.τ) (U W : Set (Row _ _ Unit)) : ∃ R : E.β → _, (∀ b, ((B.shadow Y t b).prod ((D.lattices b).shadow t)).IsUltralimitOf (R b)
    (F.graph B t b ⊓ ((D.ambient b).Γ t).comap (.snd ..))) ∧ ∀ b b' q z, Lies zone z → (E.S q.1).x z = (E.S q.1).y z → letI f := B.sheet.both ⟨0, U, W⟩ q ν z z
      (∀ t, ∀ ξ ∈ D.row t b q, (f (0, ξ)).2 ∈ D.row t b' q) → R b q ≤ (R b' q).comap f := by
  have room := hasRoom_even (.range even)
  choose z terms off using fun i => exists_terms_off room ((UltraPower.map late E.f).lies_iff.2 ((lies_both (F.C.const i 0).2 (F.C.lies t)).mono
    (Set.compl_subset_compl.2 (Set.image_mono Set.subset_union_left))))
  choose y null is using fun b => (B.C b).exists_relation F.ε E.free E.nested (D.lattices b) (B.eq b).1 (B.eq b).2.2.2 F.F F.C (le.trans F.has.top) terms
  obtain ⟨x₀, small, dvd⟩ := exists_common y null .univ
  choose x lies rank less using fun q => exists_aside (K := X.self.C) (E.T.ℓ q) (onValues E.S E.R D.V q) room (off · (E.clock.term q.1)) (x₀ q)
  refine ⟨_, fun b => is b x (by simpa only [rank] using small) fun q => (less q _ _ (D.full t b q) (D.full Y.ω b q)).trans
    ((E.T.ℓ q).anti_right ((D.lattices b).action.range_le (dvd b (Finset.mem_univ b) q))), fun b b' q u on same maps => ?_⟩
  have comm {v} (l : Lies (even '' .range even)ᶜ v) := DFunLike.congr_fun ((((on.apart (lies_move even (lies_move even l)) (zone_apart (by simp))).commute.map (E.S q.1).ι).map
    (QuaternionForms.moveHom (even.trans even))).map (D.times q).y).eq
  refine inf_le_inf (relation_stable _ _ _ _ (fun i ξ => ?_) (comm (lies q)) (fun i => comm (off i _)) (maps Y.ω)) 
    (show (D.row t b q).comap (.snd ..) ≤ ((D.row t b' q).comap (.snd ..)).comap (B.sheet.both ⟨0, U, W⟩ q ν u u) from fun ξ => maps t ξ.2)
  funext m o
  simp only [copy, LinearMap.compLeft_apply, Function.comp_apply, LinearMap.comp_apply, LinearMap.single_apply]
  obtain rfl | ne := eq_or_ne m (F.ε i).1
  · simp only [Pi.single_eq_same, LinearMap.pi_apply, move_trans]; exact D.x_frames F.F (le.trans F.has.top) on same _ ξ
  · simp only [Pi.single_eq_of_ne ne]; exact map_zero _

theorem maps_right {e z} (good : z ∈ E.terms.good.sec e) (b) (eq : e + t = t') (J : Site ↪ Site) : ((D.lattices b).shadow t).Maps ((D.lattices b).shadow t')
    (fun q => onValues E.S E.R D.V q (move J (Bridge.Terms.seq E.f z (E.clock.term q.1)))) ((D.ambient b).act (move J (E.terms.limit z))) :=
  eq ▸ (D.lattices b).maps_good E.free.holds good J t

theorem single (m : t ∈ Icc p.w p.τ) {b R} (is : ((B.shadow Y t b).prod ((D.lattices b).shadow t)).IsUltralimitOf R (F.graph B t b ⊓ ((D.ambient b).Γ t).comap (.snd ..))) :
    E.T.len (fun q => R q ⊓ comap (.fst ..) ⊥) (fun _ => ⊥) = 0 := is.single ((inf_le_inf_right _ inf_le_left).trans (F.fits B m b).single)

set_option maxHeartbeats 800000 in
theorem relates (pT : 0 ≤ p.T) (pos : 0 ≤ a) (ma : a ∈ p.𝓑) (lo : p.w + a ≤ t) (hi : t ≤ p.τ) (pδ : 0 ≤ p.δ) (lt : 3 * p.δ < δ) {b R}
    (is : ((B.shadow Y t b).prod ((D.lattices b).shadow t)).IsUltralimitOf R (F.graph B t b ⊓ ((D.ambient b).Γ t).comap (.snd ..))) (o) {θ} (good : θ ∈ E.terms.good.sec a)
    (eq : E.terms.limit θ = c.Θ a) : letI M : Formal _ _ := ⟨0, moved g E {seed c a none}, moved g E (relations (((D.input Y.slow b).present s).side o))⟩
    ∀ᶠ q in E.T.𝒰, Relates (E.T.ℓ q) (R q) (.pi .univ fun _ => B.sheet.top M t b q) (.pi .univ fun _ => B.sheet.bot M t b q)
      ((D.row (t - a) b q).map (onValues E.S E.R D.V q (E.letter θ q))) (D.Z o t b q) (.ofReal δ) := by
  obtain ⟨t, rfl⟩ : ∃ u, u + a = t := ⟨_, sub_add_cancel t a⟩
  have m : t + a ∈ Icc p.w p.τ := ⟨by linarith, hi⟩
  obtain ⟨near, key⟩ := (((F.works D b).mimics t ⟨by linarith, by linarith⟩).2 a ma hi).relates ((F.works D b).mimics _ m).1 (F.fits B m b)
    (thick_mono ⟨(D.free b).1, le_rfl⟩ (le_add_left (D.small b))) (thick_mono (D.thick o b) le_add_self) (c.Θ_scalar _)
  have top := ((D.lattices b).is_sub (E.T.len_of_le fun _ => le_rfl)).map (maps_right (D := D) good b (add_comm a t) (even.trans even))
  rw [eq, ← QuaternionForms.moveHom_apply _ (c.Θ a), move_scalar (c.Θ_scalar _)] at top
  simp only [move_trans] at top
  rw [add_sub_cancel_right]
  refine (key.of_le inf_le_left ((E.T.G.self_inf ..).trans_le near)).eventually ?_ is (F.is_top B pos hi _ b) (F.is_bot B pT hi _ o b) top
    ((D.lattices b).is_sub (E.T.len_of_le fun q => (D.le _ b q).1 o))
  rw [mul_add, cancel, ← ENNReal.ofReal_add pδ pδ, ← ENNReal.ofReal_add (by positivity) pδ, ENNReal.ofReal_lt_ofReal_iff (by linarith)]; linarith

set_option maxHeartbeats 1600000 in
theorem defect (pos : 0 ≤ a) (m : t ∈ Icc p.w p.τ) (m' : t' ∈ Icc p.w p.τ) {b R R'}
    (is : ((B.shadow Y t b).prod ((D.lattices b).shadow t)).IsUltralimitOf R (F.graph B t b ⊓ ((D.ambient b).Γ t).comap (.snd ..)))
    (is' : ((B.shadow Y t' b).prod ((D.lattices b).shadow t')).IsUltralimitOf R' (F.graph B t' b ⊓ ((D.ambient b).Γ t').comap (.snd ..))) (W) {e} (me : e ∈ Icc 0 1) {x₀} (mem : x₀ ∈ 𝓐) {x : c.R}
    (near : ‖x - show c.R from c.Q.pair.fam x₀‖ ≤ η₀) {u u' r r'} (gu : u ∈ E.terms.good.sec e) (gu' : u' ∈ E.terms.good.sec e) (gr : r ∈ E.terms.good.sec (t' - t + e))
    (gr' : r' ∈ E.terms.good.sec (t' - t + e)) : letI l := E.terms.limit; letI M : Formal _ _ := ⟨0, moved g E {seed c a none}, W⟩
    IsRatio c η₀ (t' - t) e x (l u) (l r) → IsUnit (l u) → Commute (l u) x → (e, l u) ∈ 𝓢 → (t' - t + e, l r) ∈ 𝓢 → l u' = c.act g (l u) → l r' = c.act g (l r) →
    letI φ u v q := B.sheet.both M q ν (ev (ev (E.letter u q))) (ev (ev (E.letter v q)))
    E.T.len (fun q => ((Submodule.pi .univ fun _ => B.sheet.top M (t - e) b q).prod (D.row (t - e) b q) ⊓ (R q).comap (φ u' u q)).map (φ r' r q)) R' ≤
      .ofReal p.δ + E.T.G ((D.ambient b).im (ev (ev (l (u * r - r * u)))) ((D.ambient b).Γ (t - e))) ⊥ := fun ratio unit comm mu mr eu er => by
  have low : t - e ≤ p.τ := by linarith [m.2, me.1]
  have maps {e t t' z z'} (good : z ∈ E.terms.good.sec e) (good' : z' ∈ E.terms.good.sec e) (same : E.terms.limit z' = c.act g (E.terms.limit z)) (eq : e + t = t') :
      ((B.shadow Y t b).prod ((D.lattices b).shadow t)).Maps ((B.shadow Y t' b).prod ((D.lattices b).shadow t'))
        (fun q => B.sheet.both ⟨0, moved g E {seed c a none}, W⟩ q ν (ev (ev (E.letter z' q))) (ev (ev (E.letter z q))))
        (.prodMap ((((turned (B.body Y b) g).act (ev (E.terms.limit z))).compLeft Unit).compLeft _) ((D.ambient b).act (ev (ev (E.terms.limit z))))) := by
    have := ((((B.lattices Y b).maps_good E.free.holds good' (even.trans even) t).pi Unit).pi (Fin ν)).prod (maps_right (D := D) good b (t := t) rfl (even.trans even))
    simp only [move_trans] at this
    rw [show Bridge.Terms.lim E.f z' = _ from same, ← Diagonal.True.hom_move (c.act g), eq] at this; exact this
  have top := F.is_top B (t := t - e - a) pos (by linarith) W b
  rw [sub_add_cancel] at top
  have image := ((top.prod ((D.lattices b).is_sub (t := t - e) (E.T.len_of_le fun _ => le_rfl))).inf_comap (maps gu gu' eu (add_sub_cancel ..)) is).map
    (maps gr gr' er (t' := t') (by ring))
  refine (image.len is').ge.trans ?_
  have zero := ((image.map (Shadow.snd ..)).len ((D.lattices b).is_sub (E.T.len_of_le fun _ => le_rfl))).trans (image.map (Shadow.snd ..)).near
  rw [E.T.G.map_left] at zero
  refine (E.T.G.mono_left (inf_idem _).ge).trans ((E.T.G.inf_inf ..).trans ((add_le_add le_rfl zero.le).trans ((add_zero _).trans_le ?_)))
  have aside (z : c.R) (i) : Commute (ev (ev z)) (F.C.E i 0) :=
    ((lies_move even (Variety.lies_ev z)).apart (F.C.const i 0).2 (Set.disjoint_compl_right_iff_subset.2 (Set.image_mono Set.subset_union_left))).commute
  have key := (F.fits B m b).defect (G := E.T.G) (U := (D.ambient b).Γ (t - e)) (t' := t') (ψ₀ := F.ψ B (t - e) b) (ψ' := F.ψ B t' b) (q' := ev (ev (E.terms.limit r))) ((unit.map ev).map ev)
    ((F.translatedInterior_comparison B b).comm_copy F.ε (z := ev (E.terms.limit u)) (by rw [sub_sub_cancel]; exact F.mem _ mu ratio.den) (low.trans F.has.top) (m.2.trans F.has.top))
    ((F.translatedInterior_comparison B b).comm_copy F.ε (z := ev (E.terms.limit r)) (by rw [← sub_add]; exact F.mem _ mr ratio.num) (low.trans F.has.top) (m'.2.trans F.has.top)) fun _ => ⟨aside .., aside ..⟩
  refine le_trans (E.T.G.mono_left (map_mono (inf_le_inf (prod_mono (iSup_mono fun _ => map_mono (comap_mono le_top)) le_rfl) (comap_mono inf_le_left)))) (key.trans (add_le_add
    ((mul_le_mul_right ((F.works D b).keeps _ mem x near t m t' m' ratio ratio comm me.2 (F.mem _ mu ratio.den) (F.mem _ mr ratio.num)) _).trans (cancel ..).le) (le_of_eq ?_)))
  simp only [map_sub, map_mul]

include F in
set_option maxHeartbeats 800000 in
theorem short (pT : 0 ≤ p.T) (pos : 0 ≤ a) (ma : a ∈ p.𝓑) (lo : p.w ≤ t) (hi : t + a ≤ p.τ) {r} (e : s.index r = .gens) (o b) :
    letI M : Formal _ _ := ⟨0, moved g E {seed c a none}, moved g E (relations (((D.input Y.slow b).present s).side o))⟩
    letI U := B.sheet.top ⟨0, moved g E {seed c a (some r)}, ∅⟩ (t + a) b
    ν * gap E.T.𝒰 U (B.sheet.top M (t + a) b) = 0 ∧ ν * gap E.T.𝒰 (B.sheet.top M (t + a) b) (U ⊔ B.sheet.bot M (t + a) b) ≤ .ofReal p.δ := by
  have eq (U W : ∀ q, Submodule (E.R q) (Unit → (B.sheet.carrier q).V)) :
      ν * gap E.T.𝒰 U W = E.T.len (fun q => pi .univ fun _ : Fin ν => U q) fun q => pi .univ fun _ => W q := by
    simp only [Bridge.Limit.len, QuaternionForms.Gauge.pi, ultralimit_sum]; rw [gap_eq E.gauge, E.T.len_lim]; simp
  have top := F.is_top B pos hi ∅ b; have gens := F.is_gens B pos hi e b
  have mimics := (F.works D b).mimics t ⟨lo, by linarith⟩
  refine ⟨(eq ..).trans ((gens.len top).symm.trans (E.T.G.eq_zero (iSup_mono fun _ => map_mono (comap_mono (map_mono
    (iSup₂_le fun z m => map_le_iff_le_comap.2 ((D.ambient b).maps (shared_mem (Y.slow.few.2 z m))))))))), (eq ..).trans_le <| le_trans (ultralimit_mono₂ fun q =>
      (E.T.ℓ q).anti_right (sup_le (pi_mono fun _ _ => le_sup_left) (pi_mono fun _ _ => le_sup_right))) <| (top.len (gens.sup (F.is_bot B pT hi ∅ o b))).ge.trans ?_⟩
  exact (left_gens (A := D.ambient b) (F.ψ B (t + a) b) mimics.1 (mimics.2 a ma hi).rels (F.μ.is.isRep.mul (F.has.theta _ (by linarith)) (F.μ.𝓡.one_mem' t)) Y.slow.few.2 _).trans (cancel ..).le
end Framed

theorem Input.Built.len_gens {r} (e : s.index r = .gens) (b) : E.T.len ((B.C b).U (some r)) (fun _ => ⊥) = E.T.G (Y.toScheme.gens (D.ambient b)) ⊥ := by
  rw [← E.T.len_bot, ← E.T.G.map_eq E.T.cols_injective, Submodule.map_bot, ← ((B.C b).same.2.2 (some r)).eq (.of_eq rfl)]
  have eq {V : Type} [AddCommGroup V] [Module (∀ q, E.R q) V] {f : (D.whole Y.slow s b).W →ₗ[∀ q, E.R q] V} (inj : Function.Injective f) :=
    (congrArg _ (Submodule.map_bot _).symm).trans (E.T.G.map_eq (f := f.compLeft (Fin (s.K + 1))) inj.comp_left (coeffs (D.whole Y.slow s b) r) ⊥)
  exact (eq (B.C b).injective).trans ((eq (injective_subtype _)).symm.trans (len_coeffs (D.input Y.slow b) e))

theorem Input.Built.len_lat {T m u 𝓓} {D : Input E T m} {Y : Scheme c.R k l} {slow : Y.IsSlow c T u w η} {s : Scheme.Size k l l' 𝓓} (B : D.Built slow s) (r t b) :
    gap E.T.𝒰 (fun q => ((B.sheet.carrier q).lat r).row (degree E.ω E.base t b q)) ⊥ =
    E.T.len ((B.C b).U r) (fun _ => ⊥) * .ofReal (max (t : ℝ) 0 ^ (2 * frank n - 2)) := by
  classical
  have k := (B.C b).steady.2.2 r
  have L := (k.spans E.nested E.free.convex E.free.volumes E.free.holds.nonneg E.free.relative.lattices.runs).lattices
  have size := ((k.volumes E.nested E.free.convex E.free.volumes).lattices (ENNReal.mul_ne_top (by simp) k.finite) E.free.holds.nonneg L.runs L.maps).2 t
  rw [ENNReal.ofReal_one, one_mul] at size
  rw [gap_eq E.gauge]
  exact ((B.rows.same_lat E.free E.nested (fun _ => rfl) (B.eq · |>.2.2.1) r t b).eq (.of_eq rfl)).symm.trans ((E.T.len_lim ..).trans size)

set_option maxHeartbeats 1600000 in
theorem Input.Built.alike {τ} (pν : 0 < ν) (pT : 0 ≤ p.T) (pos : 0 ≤ a) (ma : a ∈ p.𝓑) (lo : p.w ≤ w) (hi : τ + a ≤ p.τ) (pδ : 0 ≤ p.δ) (lt : 3 * p.δ < δ) (o g) :
    B.sheet.Alike ⟨0, moved g E {seed c a none}, moved g E (relations (((total D Y.slow).present s).side o))⟩ ν o g a w τ δ K η₀ 𝓐 := by
  obtain ⟨F⟩ := nonempty_framed g E Y pν Set.countable_empty
  have le : ENNReal.ofReal p.δ ≤ .ofReal δ := ENNReal.ofReal_le_ofReal (by linarith)
  refine ⟨fun q => finite_span (B.sheet.finite q) (E.terms.good_row (rows_along (F.rows_seed pos _))).1, ?_, fun count 𝓣 sub => ?_,
    E.terms.good_row (rows_along (F.rows_seed pos _)), by rintro _ ⟨_, ⟨_, rfl, rfl⟩, rfl⟩; rfl⟩
  · obtain ⟨r, e⟩ := s.onto .gens
    have each (b) := gens_eq (D.free b) Y.slow.few.2
    have bound := Y.gens (D.pos (E.index 0)) (D.free _)
    have := D.pos (E.index 0); have : 0 < p.M := this.trans_le (le_add_left (D.small _))
    rw [each, mul_right_comm (K : ℝ≥0∞), ENNReal.mul_le_mul_iff_left (by positivity) ENNReal.coe_ne_top, mul_left_comm, mul_comm, ENNReal.mul_le_mul_iff_left (by positivity) ENNReal.coe_ne_top] at bound
    obtain ⟨κ, eq, bound⟩ := ENNReal.le_coe_iff.1 bound
    refine ⟨E.terms.row ((seed c a (some r)).along (c.act g)), ⟨by simpa only [Set.image_singleton] using E.terms.good_row (rows_along (g := g) (F.rows_seed pos (some r))),
      B.gens r e⟩, κ, bound, rfl, rfl, fun b t m => ⟨?_, ?_⟩⟩
    · rw [B.len_lat, B.len_gens e, each, ← eq, max_eq_left (Rat.cast_nonneg.2 (by linarith [m.1, Y.slow.pos, Y.slow.lt, Y.slow.le]))]; ring
    have := F.short B pT pos ma (lo.trans m.1) (by linarith [m.2]) e o b
    rw [relations_eq _ (total D Y.slow), show moved g E {seed c a (some r)} = {E.terms.row ((seed c a (some r)).along (c.act g))} by simp only [moved, Set.image_singleton]] at this
    exact ⟨(mul_eq_zero.1 this.1).resolve_left (by positivity), this.2.trans le⟩
  obtain ⟨F⟩ := nonempty_framed g E Y pν count
  have mem {t} (m : t ∈ 𝓣) : t ∈ Icc p.w p.τ := ⟨by linarith [(sub m).1], by linarith [(sub m).2]⟩
  choose! R is base using fun t (m : t ∈ 𝓣) => F.exists_relation B (mem m).2 ∅ ∅
  classical
  refine ⟨fun t => if t ∈ 𝓣 then R t else fun _ _ => ⊥, fun b t m => by simp only [m, ↓reduceIte]; exact F.single B (mem m) (is t m b), fun t => ?_, fun b t m θ good eq => ?_, fun b t m t' m' e me x₀ i x near u gu u' gu' r gr r' gr' h₁ h₂ h₃ h₄ h₅ h₆ h₇ => ?_⟩
  · by_cases m : t ∈ 𝓣 <;> simp only [m, ↓reduceIte]; exacts [base t m, fun _ _ _ _ _ _ _ => bot_le]
  · simp only [m, ↓reduceIte]; rw [relations_eq _ (D.input Y.slow b)]
    exact F.relates B pT pos ma (by linarith [(sub m).1]) (mem m).2 pδ lt (is t m b) o good eq
  simp only [m, m', ↓reduceIte]
  exact (F.defect B pos (mem m) (mem m') (is t m b) (is t' m' b) _ me i near gu gu' gr gr' h₁ h₂ h₃ h₄ h₅ h₆ h₇).trans (add_le_add le le_rfl)

variable (c X) in
theorem hasSheets : HasSheets c X := fun m T a w τ δ pT pa pw pδ => by
  obtain ⟨K, η, pη, h⟩ := exists_plan (c := c) ⟨m, 0, ∅, {a}, T, w, max T (τ + a), δ / 4, ∅⟩ ⟨pT, le_max_left ..⟩ (by simp) (by simpa) pw (by positivity) bot_le Set.finite_empty nofun one_pos
  refine ⟨K, η, pη, fun 𝓐 => ?_⟩
  obtain ⟨_, _, _, s, ν, pν, -, h⟩ := h 𝓐
  obtain ⟨Y⟩ := h 1 one_pos
  exact ⟨ν, pν, fun _ _ E D j => ⟨_, _, Input.Built.alike (Y := Y) (D := D) (Classical.arbitrary _) pν pT pa (by simp) le_rfl (le_max_right ..) (by positivity) (by dsimp only; linarith) j 1⟩⟩
end FormsAsCovers.Summit.Robustness.Middle
