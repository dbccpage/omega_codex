import Gln.GaussianModel.Varieties.Fibre.FormalJets.GraphIdealPowers

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianVarieties.Fibre
open GaussianCohomology RamanujanBound RamanujanBound.Variety Function Jets Filter Module Contract Finset TensorProduct GaussianFoundations.Laurent ClassSpace
open CategoryTheory hiding Mod

variable {A k ι : Type} [CommRing A] [Field k] [Algebra A k] {X : Variety A} {Y : Variety k} {S : Blocks} [e : Embedded X S] [base : Base X] [e' : Embedded Y S] {p : A}
  {E F G M : X.Mod} {u : S.ι → ℕ} {a b n : ℕ} (H : IsResidue k p)

local notation "ρ" => Embedded.change e e'

include H

theorem IsResidue.lift {N : Y.Mod} (f : M →ₛₗ[(ρ).ring] N) (mem : ∀ g, ∀ m ∈ M.deg g, f m ∈ N.deg ((ρ).deg g)) {g n} (h : n ∈ N.deg ((ρ).deg g)) :
    n ∈ Set.range f → ∃ m ∈ M.deg g, f m = n := by
  rintro ⟨m, rfl⟩
  exact ⟨_, M.proj_mem g m, (M.proj_comm N f (H.reduces X e').inj mem g m).symm.trans (N.proj_of_mem h)⟩

variable (Y) in
theorem Nice.clean (h : Nice M) : Clean (ρ) p M := clean_iff.2 fun _ => Variety.injOn_iff.1 (h.injOn H.ne) _ trivial

variable (Y) in
theorem Nice.good_pull (h : Nice M) : e'.GoodFrom ((ρ).pull M) 0 := e'.goodFrom_of_koszul fun v i _ c m z => by
  have R := H.reduces X e'
  have cone (n : ℕ) : e.unit v + n • (e.system i).deg ∈ e.cone := add_mem (e.unit_mem_cone v) (e.unit_single i ▸ e.smul_mem_cone ..)
  have d (c : _ → M) : Koszul.d (e'.system i).val ((ρ).toPull M ∘ c) = (ρ).toPull M ∘ Koszul.d (e.system i).val c := by ext; simp [Koszul.d_apply]
  choose x hx eq using fun T => H.lift (N := (ρ).pull M) ((ρ).toPull M) (fun _ _ => (ρ).toPull_mem) (g := e.unit v + #T • (e.system i).deg) (n := c T)
    (by simpa [← Embedded.unit_single] using m.mem T) ((ρ).toPull_surjective R.surj M _)
  obtain rfl : (ρ).toPull M ∘ x = c := funext eq
  choose y hy eq using fun T => Mod.exists_preimage (p • 𝟙 M) (g := e.unit v + #T • (e.system i).deg) (n := Koszul.d (e.system i).val x T)
    (sum_mem (t := T) fun j m => zsmul_mem (M.smul_mem' ((e.system i).mem j) (hx _) (by rw [← card_erase_add_one m]; module)) _)
    (R.toPull_eq_zero.1 congr($((d x).symm.trans z) T))
  replace eq : p • y = _ := funext eq
  obtain ⟨w, hw, rfl⟩ := exists_koszul (e.system i) (h.at <| cone ·) hy <| funext fun T => h.flat (cone #T)
    (sum_mem (t := T) fun j m => zsmul_mem (M.smul_mem' ((e.system i).mem j) (hy _) (by rw [← card_erase_add_one m]; module)) _) H.ne
    (by simpa using congr(Koszul.d (e.system i).val $eq T))
  obtain ⟨t, -, eq⟩ := exists_koszul (e.system i) (h.at <| cone ·) (c := x - p • w) (fun T => sub_mem (hx T) (Submodule.smul_mem _ p (hw T))) (by simp [eq])
  exact ⟨_, (d t).trans (funext fun T => by rw [eq]; exact (map_sub ..).trans (sub_eq_self.2 (R.toPull_eq_zero.2 ⟨_, rfl⟩)))⟩

theorem Roomy.modulo (R : Roomy X a) (pos : ∀ i, 0 < u i) (l : a ≤ b) (h : Nice E) (P : Y.Mod → ℕ → Prop) (null : ∀ F : Y.Mod, Y.Null F → P F 0)
    (iso : ∀ (F G : Y.Mod) (f : F ⟶ G) x, Y.IsoOn .univ f.hom → (P F x ↔ P G x))
    (ext : ∀ (F G K : Y.Mod) (i : F ⟶ G) (π : G ⟶ K) x y, Y.ShortExact i.hom π.hom → P F x → P K y → P G (x + y))
    (layer : ∀ (V : Y.Mod) r, Y.BundleOfRank V r → P (((ρ).pull E).tensor V) r) : P ((ρ).pull ((jetOf X u a b).obj E)) (Size.rank ⟨u, u, pos, le_rfl⟩) := by
  have r := H.reduces X e'
  rw [← Size.sum_orders]
  refine (R.filtration pos l h (fun F r => Clean (ρ) p F ∧ P ((ρ).pull F) r) _ (fun F n => ⟨clean_iff.2 fun y m _ => ?_, null _ (n.pull _)⟩)
    (fun F G f x i => and_congr (injOn_congr (i.mono (Set.subset_univ _)) (i.inj.mono (Set.subset_univ _)) (LinearMap.ext fun m => (f.hom.map_smul _ m).symm))
      (iso _ _ ((ρ).pullMap f) x (i.pull _)))
    (fun F G K i π x y z s f g => ⟨f.1.ext s z g.1, ext _ _ _ ((ρ).pullMap i) ((ρ).pullMap π) x y
      (.of_on (r.injOn s z g.1) ((s.exactOn .univ).pull _ (s.surjOn _)) ((s.surjOn .univ).pull _)) f.2 g.2⟩) fun s => ?_).2
  · obtain ⟨s, e⟩ := mem_torsion_iff_forms.1 (n m) ((ρ).pt y); exact ⟨_, e⟩
  suffices ∀ (V : X.Mod) g r, X.BundleOfRank V r → Clean (ρ) p ((E.tensor V).twist g) ∧ P ((ρ).pull ((E.tensor V).twist g)) r from this _ _ _ (bundleOfRank_layer X s)
  intro V g r B
  have j : ((ρ).pull E).tensor ((ρ).pull (V.twist g)) ≅ (ρ).pull ((E.tensor V).twist g) := ((ρ).pullTensor E (V.twist g)).symm ≪≫ (ρ).pullFunctor.mapIso (E.tensorTwist V g)
  exact ⟨(h.clean Y H).tensor (F := V) B.flat, (iso _ _ j.hom _ (.of_bijective (Mod.equiv j).bijective)).1 (layer _ _ (.pull (M := V.twist g) B _))⟩

theorem Roomy.projDim (R : Roomy X a) (pos : ∀ i, 0 < u i) (l : a ≤ b) (h : Nice E) (d : Y.ProjDimLE .univ ((ρ).pull E) n) :
    Y.ProjDimLE .univ ((ρ).pull ((jetOf X u a b).obj E)) n :=
  R.modulo H pos l h (fun F _ => Y.ProjDimLE .univ F n) (fun _ z => projDimLE_of_supp (projDimLE_of_points (by simp [z.supp_eq]))) (fun _ _ _ _ i => i.projDimLE_iff)
    (fun _ _ _ _ _ _ _ s => .extension (s.injOn _) (s.exactOn _) (s.surjOn _)) fun _ _ b => have := b.finite; d.tensor b.flat

theorem Roomy.carried {K : Type} [OpField K] [Algebra k K] [Y.IsSmooth] {Z : Variety k} [Z.Projective] [Z.IsSmooth] {f : Map Z Y} [f.Linear] {r : ℝ} (R : Roomy X a)
    (pos : ∀ i, 0 < u i) (h : Nice E) (c : Carried f (ord K ((ρ).pull E)) r) {w} (big : ∀ d ∈ w, 2 * a ≤ d) :
    Carried f (ord K ((ρ).pull ((jetsOf X u a w).obj E))) (r * Size.rank ⟨u, u, pos, le_rfl⟩ ^ w.length) := by
  have := base.domain; have := base.principal
  induction w with
  | nil => simpa [jetsOf] using c
  | cons d w ih =>
    rw [List.forall_mem_cons] at big
    have n := (R.jets pos big.2).nice h
    have := n.finite; have := base.noetherian; have := base.domain
    rw [List.length_cons, pow_succ, ← mul_assoc]
    exact (R.modulo H pos (b := d - a) (by omega) n (fun F n => Y.Coherent F ∧ Carried f (ord K F) (_ * n))
      (fun _ z => ⟨z.coherent, by simpa [(isAdditive_ord K).null z] using .zero⟩) (fun F _ f _ i =>
        have s := ShortExact.of_on (f := F.incl ⊥) (g := f) (.of_injective Subtype.val_injective) (by convert (exactOn_zero_left (⊥ : Submodule Y.A F)).2 i.inj; exact Subsingleton.elim ..) i.surj
        and_congr ⟨s.coherent₃, s.coherent₂ .of_finite⟩ (by rw [ord_of_isoOn f i]))
      (fun _ _ _ i π _ _ s x y => ⟨s.coherent₂ x.1 y.1, by
        simpa [mul_add, (isAdditive_ord K).of_exactOn ⟨s.coherent₂ x.1 y.1, le_top⟩ i π (s.injOn _) (s.exactOn _) (s.surjOn _)] using x.2.add y.2⟩)
      fun V s b => have := b.finite; ⟨.of_finite, ord_mul_bundle (R := K) (W := (ρ).pull ((jetsOf X u a w).obj E)) .of_finite b.toBundle ▸ (ih big.2).mul (nilpotent_bundle b)⟩).2

omit H in
theorem exists_sections : ∃ c, ∀ (N E : Y.Mod) [Module.Finite Y.A E] (g h), Y.FlatOn .univ N → e'.GoodFrom N 0 → e'.GoodFrom E h → g - h - e'.unit c ∈ e'.cone →
    (∀ i, (E.tensor N).cohomologyDegreePart (i + 1) g = ⊥) ∧ ∀ s ∈ (E.tensor N).cohomologyDegreePart 0 g, ∃ m, Y.toH _ m = s := by
  obtain ⟨c, -, cover⟩ := e'.exists_cover
  refine ⟨(2 * Y.width + 1) • c, fun N E _ g h flat gN gE big => ?_⟩
  let Φ := N.rightExact.1
  have : Φ.Additive := ⟨Mod.hom_injective (LinearMap.rTensor_add ..)⟩
  have step (E : Y.Mod) [Module.Finite Y.A E] (h) (r : e'.GoodFrom E h) (big : g - h - e'.unit c ∈ e'.cone) : ∃ (K F : Y.Mod) (i : Φ.obj K ⟶ F) (π : F ⟶ Φ.obj E),
      Module.Finite Y.A K ∧ e'.GoodFrom K (h + e'.unit c + e'.unit c) ∧ F.Good g ∧ Y.ShortExact i.hom π.hom := by
    obtain ⟨n, π, onto, ker⟩ := cover E h r
    refine ⟨Mod.ker π, _, _, _, inferInstance, ker, ?_, shortExact_map Φ (fun _ _ _ x => x.rTensor_flat flat) (Mod.incl ..) π (·.2)
      (.of_on (.of_injective Subtype.val_injective) (.of_exact π.hom.exact_subtype_ker_map) (e'.surjOn_of_cone π onto))⟩
    exact (Mod.good_congr _ (Mod.equiv (mapPi Φ _)).bijective).2 (Mod.good_pi.2 fun _ => (Mod.good_congr _ (Mod.equiv (Mod.tensorComm .. ≪≫ N.tensorLine _)).bijective).2
      (Mod.good_twist.2 (gN.at (by convert big using 1; abel))))
  have higher (j : ℕ) : ∀ (E : Y.Mod) [Module.Finite Y.A E] (h), e'.GoodFrom E h → g - h - (2 * j) • e'.unit c + e'.unit c ∈ e'.cone →
      ∀ i, Y.width ≤ i + j → (Φ.obj E).cohomologyDegreePart (i + 1) g = ⊥ := by
    induction j with
    | zero => exact fun E _ _ _ _ i l => Mod.degreeCohomology_eq_bot_of_width_le _ (by omega) g
    | succ j ih =>
      intro E _ h r big i l
      obtain ⟨K, F, _, _, _, k, f, s⟩ := step E h r (by convert add_mem big (e'.smul_mem_cone (2 * j) c) using 1; module)
      exact s.bot₃ (f.higher i) (ih K _ k (by convert big using 1; module) _ (by omega))
  rw [e'.unit_times] at big
  obtain ⟨K, F, _, π, _, k, f, s⟩ := step E h gE (by convert add_mem big (e'.smul_mem_cone (2 * Y.width) c) using 1; module)
  have z (i) := higher Y.width K _ k (by convert big using 1; module) i le_add_self
  refine ⟨fun i => s.bot₃ (f.higher i) (z _), fun x m => ?_⟩
  obtain ⟨y, m, rfl⟩ := s.exists₃ m ((z 0).le ((s.delta 0).map_mem m))
  obtain ⟨y, -, rfl⟩ := f.exists ‹y ∈ _›
  exact ⟨π y, (mapH_toH ..).symm⟩

omit H in
theorem exists_meet (K : Type) [OpField K] [Algebra k K] [Y.IsSmooth] : ∃ c, ∀ (N F : Y.Mod) [Module.Finite Y.A N] (ν : N ⟶ F) (J : Ideal Y.A) [Y.Homog J] (g h),
    Y.FlatOn .univ N → e'.GoodFrom N 0 → e'.GoodFrom (Y.O.sub J) h → g ∈ e'.cone → g - h - e'.unit c ∈ e'.cone → Y.InjOn .univ (ν.hom.lTensor (Y.A ⧸ J)) →
    (∀ m ∈ N.deg g, ν m ∈ J • (⊤ : Submodule Y.A F) → m ∈ J • (⊤ : Submodule Y.A N)) ∧
      finrank k ((N.sub (J • ⊤)).deg g) = chi (twist g (ord K N * ord K (Y.O.sub J))) := by
  obtain ⟨c, good⟩ := exists_sections (Y := Y)
  refine ⟨c, fun N F _ ν J _ g h flat gN gJ cone big inj => ?_⟩
  obtain ⟨higher, all⟩ := good N _ g h flat gN gJ big
  let μ := (Mod.tensorComm (Y.O.sub J) N).hom ≫ Mod.tensorMap (𝟙 N) (Y.O.incl J) ≫ N.tensorRid.hom
  have range : μ.hom.range = J • ⊤ := le_antisymm (by
    rintro _ ⟨t, rfl⟩
    exact t.inductionOn (fun f m => Submodule.smul_mem_smul f.2 trivial) fun _ _ a b => by rw [map_add]; exact add_mem a b) (Submodule.smul_le.2 fun f h m _ => ⟨⟨f, h⟩ ⊗ₜ m, rfl⟩)
  let π := Mod.lift μ (J • ⊤) fun m => range.le ⟨m, rfl⟩
  have iso : Y.IsoOn .univ π.hom := .mk (Variety.injOn_iff.2 fun x _ m z => (Variety.injOn_iff.1 ((InjOn.of_injective (f := J.subtype) (S := .univ) Subtype.val_injective).lTensor flat) x trivial
    (TensorProduct.comm _ _ _ m) ((Mod.equiv N.tensorRid).map_eq_zero_iff.1 congr(($z).1))).imp (by simp [← map_smul])) (.of_surjective fun m => (range.ge m.2).imp fun _ => Subtype.ext)
  have lift {i s} (m : s ∈ (N.sub (J • ⊤)).cohomologyDegreePart i g) := Mod.exists_preimage (Mod.mapH π i) m ((Mod.mapH_bijective iso i).2 s)
  have g₂ : (N.sub (J • ⊤)).Good g := .of (fun m hm t => Subtype.ext ((gN.at (by simpa)).eq_zero hm (map_mem_torsion (Submodule.subtype _) t)))
    (fun s m => by obtain ⟨t, n, rfl⟩ := lift m; obtain ⟨t, rfl⟩ := all t n; exact ⟨π t, by simp⟩)
    fun i => eq_bot_iff.2 fun s m => by obtain ⟨t, n, rfl⟩ := lift m; exact (congrArg _ ((higher i).le n)).trans (map_zero _)
  refine ⟨fun m hm z => (Submodule.Quotient.mk_eq_zero _).1 <| (Mod.good₃ (f := N.incl (J • ⊤)) (g := N.toQuot _) Subtype.val_injective (LinearMap.exact_subtype_mkQ _)
    (Submodule.mkQ_surjective _) g₂ (gN.at (by simpa))).eq_zero ⟨m, hm, rfl⟩ <| (quotTensorEquivQuotSMul_mk_one_tmul J m) ▸
      map_mem_torsion (quotTensorEquivQuotSMul N J).toLinearMap (mem_torsion_iff_forms (M := (Y.O.quot J).tensor N).2 fun x =>
        (Mod.injOn_iff (Mod.tensorMap (𝟙 (Y.O.quot J)) ν)).1 inj x trivial _ ((quotTensorEquivQuotSMul F J).map_eq_zero_iff.1
          ((quotTensorEquivQuotSMul_mk_one_tmul J (ν m)).trans ((Submodule.Quotient.mk_eq_zero _).2 z)))), ?_⟩
  rw [mul_comm, ord_mul_bundle .of_finite ⟨‹_›, flat⟩, ord_of_isoOn π iso, twist_ord, chi_ord .of_finite, Mod.euler_twist, zero_add, g₂.euler]
  rfl

variable [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar]

variable (Y u a) in
def Ripens (n : ℕ) (E : Ord X) (M : X.Mod) : Prop := ∃ ν : M ⟶ _, Models u a (E.set u) ν ∧ Y.ProjDimLE .univ ((ρ).pull M) (n - 1) ∧
  (n = 0 → ∀ J : Ideal Y.A, Y.InjOn .univ (((ρ).pullMap ν).hom.lTensor (Y.A ⧸ J)))

omit H in
theorem injOn_of_comp {ν : E ⟶ F} {r : F ⟶ G} {i} (eq : ν ≫ r = i) (J : Ideal Y.A) (h : Y.InjOn .univ (((ρ).pullMap i).hom.lTensor (Y.A ⧸ J))) :
    Y.InjOn .univ (((ρ).pullMap ν).hom.lTensor (Y.A ⧸ J)) := Variety.injOn_iff.2 fun x _ m z => Variety.injOn_iff.1 h x trivial m <| by
  rw [← eq, show ((ρ).pullMap (ν ≫ r)).hom = ((ρ).pullMap r).hom ∘ₗ ((ρ).pullMap ν).hom from congr(($((ρ).pullFunctor.map_comp ν r)).hom), LinearMap.lTensor_comp_apply, z, map_zero]

omit H in
theorem Roomy.ripens_unit (R : Roomy X a) (pos : ∀ i, 0 < u i) : Ripens Y u a n (.unit X) (X.O.twist (a • e.unit u)) :=
  ⟨Mod.piLift fun _ => 𝟙 _, ⟨nice_line (R.line pos), fun _ _ e => congr($e ()), fun _ f _ => iff_of_true trivial ⟨f (), rfl⟩, fun _ _ _ _ _ => id⟩,
    (projDimLE_of_projective (M := Y.A)).of_equiv (Mod.equiv (ρ).pullStructureSheafIso.symm), fun _ J => injOn_of_comp (r := Mod.piProj _ ()) (i := 𝟙 _) rfl J <| by
      rw [show ((ρ).pullMap (𝟙 _)).hom = .id from congr(($((ρ).pullFunctor.map_id _)).hom), LinearMap.lTensor_id]; exact .of_injective injective_id⟩

theorem Roomy.ripens_omega (R : Roomy X a) (pos : ∀ i, 0 < u i) {E : Ord X} {d} (l : 2 * a ≤ d) (h : Ripens Y u a (n + 1) E M) : ∃ K, Ripens Y u a n (E.omega d) K ∧
    Seq K (.pi fun _ : Fin (finrank A (Submodule.span A (E.deg u d))) => X.O.twist (a • e.unit u)) ((jetOf X u a (d - a)).obj M) := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' (show a ≤ d by omega)
  obtain ⟨ν, h, d, -⟩ := h
  obtain ⟨K, μ, i, π, m, s, r, eq⟩ := h.omega' (b := b) R pos (by omega)
  have nJ := (R.jet pos (b := b) (by omega)).nice h.nice
  have := nJ.finite
  replace d := R.projDim H pos (b := b) (by omega) h.nice d
  have inj := (H.reduces X e').injOn s.out s.zero (nJ.clean Y H)
  have ex := (s.out.exactOn .univ).pull (ρ) (s.out.surjOn _)
  have onto := (s.out.surjOn .univ).pull (ρ)
  rw [h.finrank, Nat.add_sub_cancel]
  exact ⟨K, ⟨μ, m, .kernel inj ex onto ((((projDimLE_of_projective (M := Y.A)).of_equiv (Mod.equiv (ρ).pullStructureSheafIso.symm)).pow _).of_equiv
    (Mod.equiv ((ρ).pullPi fun _ => X.O.twist (a • e.unit u)).symm)) (d.mono le_rfl (by omega)),
    fun z J => injOn_of_comp eq J ((projDimLE_zero_iff.1 (d.mono le_rfl (by omega))).injOn_lTensor_of_coker inj ex onto)⟩, m.nice, (nice_line (R.line pos)).pi _, nJ, i, π, s⟩

end GaussianVarieties.Fibre
