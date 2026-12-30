import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.GoodDegrees
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.Vanishing
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.Stalks
import Gln.GaussianModel.Ramanujan.Variety.Points.Devissage
import Gln.GaussianModel.Ramanujan.Variety.Points.LargeDegrees

noncomputable section
namespace RamanujanBound.Variety
open CategoryTheory Function Filter
variable {k : Type} [CommRing k] {X : Variety k} {M : X.Mod} {h : X.G}

theorem Null.H_eq_bot (h : X.Null M) (i : ℕ) (g : X.G) : (M.H i).deg g = ⊥ := eq_bot_iff.2 fun c _ => h.H_eq_zero c

theorem Coherent.exists_finite (hM : X.Coherent M) : ∃ (N : X.Mod) (_ : Module.Finite X.A N) (f : N ⟶ M), X.IsoOn .univ f.hom := by
  obtain ⟨S, _, fg, z⟩ := hM.exists_homog
  exact ⟨M.sub S, Module.Finite.iff_fg.2 fg, M.incl S, isoOn_subtype.2 (by simp [z.supp_eq])⟩

theorem Polarises.exists_form (hh : X.Polarises h) (x : X.Point) :
    ∃ (t : ℕ) (s : X.Form), s.deg = t • h ∧ s.val ∈ X.irr.radical ∧ s.val ∉ x.ideal := by
  obtain ⟨t, ht, a, ha, n⟩ := ((eventually_gt_atTop 0).and (hh.ample x 0)).exists
  rw [zero_add] at ha
  exact ⟨t, ⟨_, a, ha⟩, rfl, hh.irrelevant ht ha, n⟩

namespace Mod
variable {N Q : X.Mod} {d : X.G}

theorem fg_of_surjective (f : M ⟶ N) (hf : Surjective f.hom) (h : (M.deg d).FG) : (N.deg d).FG := by
  convert h.map (f.hom.restrictScalars k)
  exact le_antisymm (fun n hn => exists_preimage f hn (hf n)) (Submodule.map_le_iff_le_comap.2 fun _ => f.map_mem)

theorem fg_of_injective [IsNoetherianRing k] (f : M ⟶ N) (hf : Injective f.hom) (h : (N.deg d).FG) : (M.deg d).FG :=
  Submodule.fg_of_fg_map_injective (f.hom.restrictScalars k) hf (h.of_le (Submodule.map_le_iff_le_comap.2 fun _ => f.map_mem))

theorem fg_of_exact [IsNoetherianRing k] (f : M ⟶ N) (g : N ⟶ Q) (e : Function.Exact f.hom g.hom) (h : (M.deg d).FG) (h' : (Q.deg d).FG) :
    (N.deg d).FG :=
  Submodule.fg_of_fg_map_of_fg_inf_ker (g.hom.restrictScalars k) (h'.of_le (Submodule.map_le_iff_le_comap.2 fun _ => g.map_mem))
    ((h.map (f.hom.restrictScalars k)).of_le fun n hn => exists_preimage f hn.1 ((e n).1 hn.2))

theorem Good.fg (h : M.Good d) (fg : (M.deg d).FG) : ∀ i, ((M.H i).deg d).FG
  | 0 => (SetLike.coe_injective h.bijOn.image_eq : (M.deg d).map ((X.toH M).restrictScalars k) = (M.H 0).deg d) ▸ fg.map _
  | i + 1 => h.higher i ▸ Submodule.fg_bot

theorem exists_shortExact_forms (M : X.Mod) {ι : Type} [Fintype ι] {s : ι → X.A} (hs : ∀ j, s j ∈ X.deg d) (irr : X.irr ≤ (Ideal.span (.range s)).radical) :
    ∃ f : pi (fun _ : ι => M) ⟶ M.twist d, f.hom = ∑ j, s j • .proj j ∧ X.ShortExact (incl _ f.hom.ker).hom f.hom := by
  refine ⟨piDesc fun j => M.mul ⟨d, s j, hs j⟩, hom_sum .., .ker (null_quotient.2 fun m a ha => (irr ha).imp fun r hr => ?_)⟩
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 hr
  exact ⟨(c · • m), by simp [← hc, Finset.sum_smul, mul_smul]⟩

structure IsSlice (N : X.Mod) {Q : X.Mod} (s : X.Form) (q : N.twist s.deg ⟶ Q) : Prop where
  inj : Injective (N.mul s).hom
  exact : Function.Exact (N.mul s).hom q.hom
  surj : Surjective q.hom

namespace IsSlice
variable {s : X.Form} {q : N.twist s.deg ⟶ Q} (S : N.IsSlice s q)
include S

theorem short : X.ShortExact (N.mul s).hom q.hom := .of_exact S.inj S.exact S.surj
theorem finite [Module.Finite X.A N] : Module.Finite X.A Q := .of_surjective _ S.surj

theorem supp_subset {x : X.Point} (h : x ∈ X.supp Q) : x ∈ X.supp N ∧ s.val ∈ x.ideal :=
  ⟨supp_subset_of_surjective _ S.surj h, by_contra fun n =>
    Variety.notMem_supp.2 (S.surj.forall.2 fun m => ⟨_, n, (map_smul ..).symm.trans (S.exact.apply_apply_eq_zero m)⟩) h⟩

theorem lt {x y : X.Point} (e : X.supp N = .Ici x) (n : s.val ∉ x.ideal) (h : y ∈ X.supp Q) : x < y :=
  lt_of_le_of_ne (e.le (S.supp_subset h).1) fun e => n (e ▸ (S.supp_subset h).2)

theorem mem_supp [Module.Finite X.A N] {x : X.Point} (h : x ∈ X.supp N) (hs : s.val ∈ x.ideal) : x ∈ X.supp Q := by
  have le : q.hom.ker ≤ (x.ideal • ⊤ : Submodule X.A N) := fun n z =>
    let ⟨_, e⟩ := (S.exact n).1 z
    e ▸ Submodule.smul_mem_smul hs trivial
  rw [← supp_congr (q.hom.quotKerEquivOfSurjective S.surj)]
  exact supp_subset_of_surjective _ (Submodule.factor_surjective le) (supp_modIdeal.ge ⟨h, le_refl x.ideal⟩)

theorem good (hs : s.val ∈ X.irr.radical) (H : ∀ r : ℕ, Q.Good (d + r • s.deg)) : N.Good d := by
  have next {d} (H : ∀ r : ℕ, Q.Good (d + r • s.deg)) : Q.Good d ∧ ∀ r : ℕ, Q.Good (d + s.deg + r • s.deg) :=
    ⟨by simpa using H 0, fun r => by convert H (r + 1) using 1; module⟩
  have mul {i} (c : X.H i N) : X.mapH i (N.mul s).hom c = s.val • c := mapH_lsmul ..
  refine .of (fun m _ t => ?_) (fun c hc => ?_) fun i => eq_bot_iff.2 fun c hc => ?_
  · obtain ⟨r, hr⟩ := exists_pow_smul_eq_zero hs t
    exact (IsSMulRegular.pow (M := N) (a := s.val) r S.inj).right_eq_zero_of_smul hr
  · obtain ⟨r, hr⟩ := Variety.exists_toH_eq_pow_smul hs c
    induction r generalizing d c with
    | zero => simpa using hr
    | succ r ih =>
      have hc' := (N.H 0).smul_mem' s.mem hc (add_comm ..)
      obtain ⟨m, hm, e : X.toH N m = _⟩ := exists_preimage N.toH hc' (ih (next H).2 _ hc' (by rwa [← mul_smul, ← pow_succ]))
      rw [← mul] at e
      obtain ⟨m, rfl⟩ := (S.exact m).1 <| (next H).1.eq_zero (q.map_mem hm) <| toH_eq_zero.1 <| (S.short.exact₂ 0 (X.toH N m)).2 ⟨c, e.symm⟩
      exact ⟨m, S.short.injective e⟩
  · obtain ⟨r, hr⟩ := exists_pow_smul_eq_zero hs (X.null_H N i c)
    induction r generalizing d c with
    | zero => simpa using hr
    | succ r ih =>
      obtain ⟨b, hb, rfl⟩ := S.short.exists₁ hc <| (mul c).trans <|
        ih (next H).2 _ ((N.H _).smul_mem' s.mem hc (add_comm ..)) (by rwa [← mul_smul, ← pow_succ])
      exact (next H).1.δ_eq_zero S.short S.surj hb

theorem fg [IsNoetherianRing k] (H : ∀ i, ((Q.H i).deg d).FG) {i : ℕ} (h : ((N.H i).deg (d + s.deg)).FG) : ((N.H i).deg d).FG := by
  replace h : ((N.twist s.deg).cohomologyDegreePart i d).FG := by rwa [cohomologyDegreePart_twist]
  cases i with
  | zero => exact fg_of_injective (mapH (N.mul s) 0) S.short.injective h
  | succ i => exact fg_of_exact (S.short.delta i) (mapH (N.mul s) _) (S.short.exact₁ i) (H i) h

end IsSlice

theorem isSlice (N : X.Mod) {s : X.Form} (h : Injective (N.mul s).hom) : ∃ (Q : X.Mod) (q : N.twist s.deg ⟶ Q), N.IsSlice s q :=
  have key {M N : X.Mod} (f : M ⟶ N) : ∃ (Q : X.Mod) (q : N ⟶ Q), Function.Exact f.hom q.hom ∧ Surjective q.hom :=
    ⟨_, N.toQuot f.hom.range, f.hom.exact_map_mkQ_range, Submodule.mkQ_surjective _⟩
  let ⟨Q, q, a, b⟩ := key (N.mul s)
  ⟨Q, q, h, a, b⟩

theorem slice_induction [IsNoetherianRing X.A] (M : X.Mod) [Module.Finite X.A M] {P : X.Mod → Prop}
    (null : ∀ (N : X.Mod) [Module.Finite X.A N], X.Null N → P N)
    (point : ∀ x ∈ X.supp M, ∀ (N : X.Mod) [Module.Finite X.A N], X.supp N = .Ici x →
      (∀ s : X.Form, s.val ∉ x.ideal → ∃ (Q : X.Mod) (q : N.twist s.deg ⟶ Q), N.IsSlice s q ∧ P Q) → P N)
    (ext : ∀ (K N Q : X.Mod) [Module.Finite X.A K] [Module.Finite X.A N] [Module.Finite X.A Q] (f : K ⟶ N) (g : N ⟶ Q),
      Injective f.hom → Surjective g.hom → Function.Exact f.hom g.hom → P K → P Q → P N) : P M := by
  refine M.devissage_strong null (fun x hx ih g => ?_) ext
  let N := (X.O.quot x.ideal).twist g
  have : Module.Finite X.A N := inferInstanceAs (Module.Finite X.A (X.A ⧸ x.ideal))
  have e : X.supp N = .Ici x := supp_quot_ring
  refine point x hx N e fun s n => ?_
  obtain ⟨Q, q, S⟩ := N.isSlice (s := s) (mul_right_injective₀ (M₀ := X.A ⧸ x.ideal) (mt Ideal.Quotient.eq_zero_iff_mem.1 n))
  have := S.finite
  exact ⟨Q, q, S, ih Q fun _ => S.lt e n⟩

end Mod

variable [X.Projective]

theorem Polarises.eventually_good (hh : X.Polarises h) (M : X.Mod) [Module.Finite X.A M] (g : X.G) : ∀ᶠ n : ℕ in atTop, M.Good (g + n • h) := by
  refine M.slice_induction (P := fun N => ∀ g, ∀ᶠ n : ℕ in atTop, N.Good (g + n • h))
    (fun N _ z g => (hh.eventually_eq_bot N z g).mono fun _ => (Mod.good_of_null z).2) (fun x _ N _ _ H g => ?_)
    (fun K N Q _ _ _ f q a b c hK hQ g => ((hK g).and (hQ g)).mono fun _ e => Mod.good₂ a c b e.1 e.2) g
  obtain ⟨t, s, e, hs, n⟩ := hh.exists_form x
  obtain ⟨Q, q, S, hQ⟩ := H s n
  filter_upwards [eventually_forall_ge_atTop.2 (hQ g)] with n hn
  exact S.good hs fun r => by convert hn (n + r * t) (by omega) using 1; rw [e]; module

theorem Coherent.finite_H (hM : X.Coherent M) (i : ℕ) (g : X.G) : Module.Finite k ((M.H i).deg g) := by
  have := Projective.noetherian X
  obtain ⟨N, _, f, hf⟩ := hM.exists_finite
  refine Module.Finite.iff_fg.2 (Mod.fg_of_surjective (Mod.mapH f i) (Mod.mapH_bijective hf i).2 ?_)
  refine N.slice_induction (P := fun N => ∀ i g, ((N.H i).deg g).FG) (fun N _ z i g => z.H_eq_bot i g ▸ Submodule.fg_bot) (fun x _ N _ _ H i g => ?_)
    (fun K N Q _ _ _ f q a b c hK hQ i g =>
      Mod.fg_of_exact (Mod.mapH f i) (Mod.mapH q i) ((ShortExact.of_exact a c b).exact₂ i) (hK i g) (hQ i g)) i g
  obtain ⟨h, hh⟩ := Projective.exists_polarises (X := X)
  obtain ⟨t, ht, a, ha, n⟩ := ((eventually_ne_atTop 0).and (hh.ample x 0)).exists
  rw [zero_add] at ha
  obtain ⟨Q, q, S, hQ⟩ := H ⟨_, a, ha⟩ n
  obtain ⟨r, hr⟩ := ((hh.nsmul ht).eventually_good N g).exists
  replace hr := hr.fg (N.fg_deg _) i
  induction r with
  | zero => rwa [zero_smul, add_zero] at hr
  | succ r ih => exact ih (S.fg (hQ · _) (by rwa [succ_nsmul, ← add_assoc] at hr))

instance (M : X.Mod) [Module.Finite X.A M] (i : ℕ) (g : X.G) : Module.Finite k (M.cohomologyDegreePart i g) := Coherent.finite_H .of_finite i g

theorem eventually_H_add_generated {T : Set X.G} {e : X.G} (he : X.Generated e)
    (H : ∀ M : X.Mod, X.Coherent M → ∀ g i, ∀ᶠ n : ℕ in atTop, ∀ t ∈ T, (M.H (i + 1)).deg (g + n • h + t) = ⊥) (i : ℕ) :
    ∀ M : X.Mod, X.Coherent M → ∀ g, ∀ᶠ n : ℕ in atTop, ∀ t ∈ T, ∀ r : ℕ, (M.H (i + 1)).deg (g + n • h + t + r • e) = ⊥ := by
  induction i using X.descend with
  | top i z => exact fun M _ _ => .of_forall fun _ _ _ _ => eq_bot_iff.2 fun c _ => z M _ i.le_succ c
  | step i ih =>
    intro M hM g
    obtain ⟨_, s, hs, irr⟩ := he.exists_forms
    obtain ⟨f, -, E⟩ := M.exists_shortExact_forms hs irr
    filter_upwards [H M hM g i, ih _ (E.coherent₁ (.pi fun _ => hM)) g] with n a b t ht r
    induction r with
    | zero => rw [zero_smul, add_zero]; exact a t ht
    | succ r c =>
      rw [succ_nsmul, ← add_assoc]
      exact (M.cohomologyDegreePart_twist ..).symm.trans (E.bot₃ (Mod.H_pi_eq_bot.2 fun _ => c) (b t ht r))

theorem Polarises.eventually_H_eq_bot (hh : X.Polarises h) (E : Finset X.G) (hE : ∀ e ∈ E, X.Generated e) :
    ∀ M : X.Mod, X.Coherent M → ∀ g i, ∀ᶠ n : ℕ in atTop, ∀ t ∈ AddSubmonoid.closure (E : Set X.G), (M.H (i + 1)).deg (g + n • h + t) = ⊥ := by
  induction E using Finset.induction with
  | empty =>
    intro M hM g i
    obtain ⟨N, _, f, hf⟩ := hM.exists_finite
    filter_upwards [hh.eventually_good N g] with n hn t ht
    rw [show t = 0 by simpa using ht, add_zero]
    exact Mod.eq_bot_of_surjective (Mod.mapH f _) (Mod.mapH_bijective hf _).2 (hn.higher i)
  | insert e E _ ih =>
    rw [Finset.forall_mem_insert] at hE
    intro M hM g i
    filter_upwards [eventually_H_add_generated (T := AddSubmonoid.closure (E : Set X.G)) hE.1 (ih hE.2) i M hM g] with n hn t ht
    rw [Finset.coe_insert, ← Set.union_singleton, AddSubmonoid.closure_union] at ht
    obtain ⟨t, mem, _, l, rfl⟩ := AddSubmonoid.mem_sup.1 ht
    obtain ⟨r, rfl⟩ := AddSubmonoid.mem_closure_singleton.1 l
    rw [← add_assoc]
    exact hn t mem r

theorem Ample.eventually_H_eq_bot_uniform (hh : X.Ample h) (hM : X.Coherent M) (g : X.G) (E : Finset X.G) (hE : ∀ e ∈ E, X.Generated e) :
    ∀ᶠ n : ℕ in atTop, ∀ e ∈ AddSubmonoid.closure (E : Set X.G), ∀ i, (M.H (i + 1)).deg (g + n • h + e) = ⊥ := by
  obtain ⟨p, hp⟩ := Projective.exists_polarises (X := X)
  obtain ⟨N, pos, gen⟩ := ((eventually_gt_atTop 0).and (hh.eventually_generated (-p))).exists
  obtain ⟨r, hr⟩ := X.exists_H_eq_zero
  have := eventually_all.2 fun j : Fin N × Fin r =>
    hp.eventually_H_eq_bot (insert _ E) (Finset.forall_mem_insert .. |>.2 ⟨gen, hE⟩) M hM (g + j.1.1 • h) j.2
  filter_upwards [(Nat.tendsto_div_const_atTop pos.ne').eventually this] with n hn e he i
  obtain l | l := lt_or_ge i r
  · refine .trans (congrArg _ ?_) (hn (⟨_, n.mod_lt pos⟩, ⟨i, l⟩) (e + (n / N) • (-p + N • h))
      (add_mem (AddSubmonoid.closure_mono (by simp) he) (nsmul_mem (AddSubmonoid.subset_closure (by simp)) _)))
    conv_lhs => rw [← n.mod_add_div N]
    simp only [add_smul, mul_nsmul, smul_add, smul_neg]
    abel
  · exact eq_bot_iff.2 fun c _ => hr M _ (by omega) c

theorem Ample.eventually_H_eq_bot (hh : X.Ample h) (hM : X.Coherent M) (g : X.G) :
    ∀ᶠ n : ℕ in atTop, ∀ i, (M.H (i + 1)).deg (g + n • h) = ⊥ :=
  (hh.eventually_H_eq_bot_uniform hM g ∅ (by simp)).mono fun n e => add_zero (g + n • h) ▸ e 0 (zero_mem _)

theorem Ample.exists_pow_smul_H (hh : X.Ample h) {a : X.A} (ha : a ∈ X.deg h) (i : ℕ) :
    ∀ (M : Type) [AddCommGroup M] [Module X.A M] (c : X.H (i + 1) M), ∃ n : ℕ, a ^ n • c = 0 := by
  induction i using X.descend with
  | top i z => exact fun M _ _ _ => ⟨0, z M _ i.le_succ _⟩
  | step i ih =>
    intro M _ _ c
    have O (c : X.O.H (i + 1)) : c ∈ Submodule.torsion' X.A (X.H (i + 1) X.A) (Submonoid.powers a) := by
      induction c using Mod.induction with
      | add _ _ x y => exact add_mem x y
      | mem g c hc =>
        obtain ⟨n, hn⟩ := (hh.eventually_H_eq_bot (M := X.O) .of_finite g).exists
        exact ⟨⟨_, n, rfl⟩, (hn i).le ((X.O.H _).smul_mem' (X.pow_mem ha n) hc (add_comm ..))⟩
    let f := Finsupp.linearCombination X.A (id : M → M)
    have E : X.ShortExact (M := f.ker) (N := M →₀ X.A) f.ker.subtype f :=
      .of_exact f.ker.injective_subtype f.exact_subtype_ker_map (Finsupp.linearCombination_id_surjective X.A M)
    obtain ⟨n, hn⟩ := ih _ (E.δ _ c)
    obtain ⟨b, hb⟩ := (E.exact₃ _ (a ^ n • c)).1 (by rwa [map_smul])
    obtain ⟨t, ht⟩ := (((X.isSum_finsupp X.A M).H _).sum b).exists
    obtain ⟨⟨_, r, rfl⟩, hr : a ^ r • b = 0⟩ : b ∈ Submodule.torsion' X.A _ (Submonoid.powers a) := ht ▸ Submodule.sum_mem _ fun j _ => by
      obtain ⟨s, e⟩ := O (X.mapH _ (Finsupp.lapply j) b)
      exact ⟨s, by rw [Submonoid.smul_def] at e ⊢; rw [← map_smul, e, map_zero]⟩
    exact ⟨r + n, by rw [pow_add, mul_smul, ← hb, ← map_smul, hr, map_zero]⟩

theorem Ample.affine (hh : X.Ample h) {a : X.A} (ha : a ∈ X.deg h) : X.Affine a := fun M _ _ b i c =>
  let ⟨n, e⟩ := hh.exists_pow_smul_H ha i M c
  (pow_smul_bijective (smul_bijective_H b _) n).1 (by simpa)

end RamanujanBound.Variety
