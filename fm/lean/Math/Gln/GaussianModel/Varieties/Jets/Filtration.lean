import Gln.GaussianModel.Varieties.Jets.ThickDiagonalLayers
import Gln.GaussianModel.Varieties.Jets.ThickGraphProduct

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianVarieties.Jets
open RamanujanBound RamanujanBound.Variety Finset Function Filter TensorProduct CategoryTheory

variable {k : Type} [CommRing k] {X Y : Variety k} {S : Blocks} (p : Map Y X) [p.Linear]

abbrev graph : Map Y (X.prod Y) := p.pair (.id Y)

theorem graph_cross (r) : (graph p).ring ((cross p).ring r) = p.ring ((diagonal X).ring r) :=
  box_induction (fun _ _ => by simp only [map_mul, cross_snd]; simp only [pair_fst, pair_snd]; rfl) (fun _ _ a b => by simp only [map_add, a, b]) r

theorem isoOn_push_graph {E F : Y.Mod} (f : E ⟶ F) (h : Y.IsoOn .univ f.hom) : (X.prod Y).IsoOn .univ ((graph p).pushMap f).hom := by
  have ex (z : (X.prod Y).Point) : ∃ s : Y.Form, s.val ∈ Y.irr ∧ (X.snd Y).ring s.val ∉ z.ideal := exists_form ((X.snd Y).irr_not_le z)
  refine .mk (Mod.injOn_of_deg _ fun z _ d m k zero => ?_) (Mod.surjOn_of_deg _ fun z _ d m k => ?_) <;> obtain ⟨s, irr, out⟩ := ex z
  all_goals have mem (n) := Mod.smul_mem _ ((X.prod Y).pow_mem ((X.snd Y).map_mem s.mem) n) k
  · obtain ⟨n, q⟩ := (Mod.injOn_chart f (Ideal.le_radical irr)).1 (h.inj.mono le_top) ((graph p).fromPush E m) (by rw [← Map.fromPush_pushMap, zero, map_zero])
    exact ⟨_, z.ideal.primeCompl.pow_mem out n, (graph p).push_eq (mem n) (zero_mem _) (by rw [LinearMap.map_smulₛₗ, map_pow, pair_snd, map_zero]; exact q)⟩
  · obtain ⟨n, q⟩ := (Mod.surjOn_chart f (Ideal.le_radical irr)).1 (h.surj.mono le_top) ((graph p).fromPush F m)
    exact ⟨_, z.ideal.primeCompl.pow_mem out n, (graph p).exists_pushMap f (mem n) (by rw [LinearMap.map_smulₛₗ, map_pow, pair_snd]; exact q)⟩

variable [e : Embedded X S] [base : Base X]

theorem isoOn_unit_graph (K : (X.prod Y).Mod) (kill : ∀ r ∈ ⨆ i, e.diag i, ∀ m : K, (cross p).ring r • m = 0) : (X.prod Y).IsoOn .univ ((graph p).unit K).hom := by
  let π := (graph p).unit K
  have val (q) : (graph p).fromPush _ (π q) = (graph p).toPull K q := (graph p).fromPush_pushLift ..
  suffices ∀ z : (X.prod Y).Point, (∀ d, ∀ m ∈ K.deg d, π m = 0 → ∃ a ∉ z.ideal, a • m = 0) ∧
      ∀ d, ∀ ξ ∈ ((graph p).push ((graph p).pull K)).deg d, ∃ a ∉ z.ideal, ∃ m, π m = a • ξ from
    .mk (Mod.injOn_of_deg π fun z _ => (this z).1) (Mod.surjOn_of_deg π fun z _ => (this z).2)
  intro z
  by_cases l : ⨆ i, e.diag i ≤ z.ideal.comap (cross p).ring
  swap
  · obtain ⟨f, h, n⟩ := exists_form l
    exact ⟨fun _ m _ _ => ⟨_, n, kill _ h m⟩, fun d ξ m => ⟨_, n, 0, (graph p).push_eq (π.map_mem (zero_mem _)) (Mod.smul_mem _ ((cross p).map_mem f.mem) m)
      (by rw [LinearMap.map_smulₛₗ, graph_cross, diagonal_diag h, p.ring.map_zero, zero_smul, map_zero, map_zero])⟩⟩
  obtain ⟨χ, hy, hx⟩ := exists_charts ((cross p).irr_not_le z) l
  replace hx (v) : (X.fst Y).ring (mon e χ.axis v) ∉ z.ideal := pair_fst (X.fst Y) (p.comp (X.snd Y)) _ ▸ hx v
  replace hy (v) : (X.snd Y).ring (p.ring (mon e χ.axis v)) ∉ z.ideal := cross_snd p _ ▸ mon_notMem hy v
  refine ⟨fun d m hm zero => ?_, fun d ξ m => ?_⟩
  · have unit (φ : X.A →+* (X.prod Y).A) (h : φ (mon e χ.axis 1) ∉ z.ideal) : ∀ i, IsUnit (algebraMap _ z.Ring (φ ((e.system i).val (χ i).axis))) := by
      simpa only [mon, map_prod, IsUnit.prod_univ_iff, Pi.one_apply, pow_one] using IsLocalization.map_units z.Ring (⟨_, h⟩ : z.ideal.primeCompl)
    choose x qx using unit _ (hx 1)
    choose y qy using unit ((X.snd Y).ring.comp p.ring) (hy 1)
    let c (g) := ∏ i, (y i / x i) ^ e.degree.symm g i
    have add (g h) : c (g + h) = c g * c h := by simp [c, zpow_add, prod_mul_distrib]
    let ι := LocalizedModule.mkLinearMap z.ideal.primeCompl K
    have swap {g a} (h : a ∈ X.deg g) : ∀ m, c g • ι ((X.fst Y).ring a • m) = ι ((X.snd Y).ring (p.ring a) • m) := by
      refine e.form_induction (C := fun g a => ∀ m, c g • ι ((X.fst Y).ring a • m) = ι ((X.snd Y).ring (p.ring a) • m))
        (fun _ _ => by simp only [Map.Linear.commutes, show c 0 = 1 by simp [c], one_smul, Algebra.algebraMap_self_apply]) (by simp)
        (fun _ _ _ a b m => by simp only [map_add, add_smul, smul_add, a, b]) (fun g i j a _ ih m => ?_) h
      rw [add, mul_comm, mul_smul, map_mul, mul_smul, ih, mul_comm a, map_mul, map_mul, mul_smul, smul_comm _ _ m,
        show c (e.system i).deg = (x i)⁻¹ * y i by simp [c, Embedded.system, Pi.single_apply, div_eq_inv_mul], mul_smul, inv_smul_eq_iff]
      have := congrArg ι (kill _ (Ideal.mem_iSup_of_mem i (minor_mem_diag e i j (χ i).axis)) ((X.snd Y).ring (p.ring a) • m))
      simp only [Embedded.minor, map_sub, map_mul, pair_fst, cross_snd, sub_smul, mul_smul, map_zero, sub_eq_zero] at this
      rw [Units.smul_def, Units.smul_def, qx, qy, algebraMap_smul, algebraMap_smul, ← ι.map_smul, ← ι.map_smul, ← this, smul_comm]; rfl
    obtain ⟨u, hu⟩ : ∃ u : K →+ z.Stalk K, ∀ g, ∀ m ∈ K.deg g, u m = c g.1 • ι m := by
      classical
      exact ⟨(DirectSum.toAddMonoid fun g => c g.1 • ι.toAddMonoidHom.comp (K.deg g).subtype.toAddMonoidHom).comp (DirectSum.decomposeAddEquiv K.deg).toAddMonoidHom,
        fun g m h => (congrArg (DirectSum.toAddMonoid _) (DirectSum.decompose_of_mem K.deg h)).trans (DirectSum.toAddMonoid_of ..)⟩
    let := Module.compHom (z.Stalk K) (X.snd Y).ring
    let v : K →ₛₗ[(graph p).ring] z.Stalk K := ⟨u.toAddHom, fun r m => show u (r • m) = (X.snd Y).ring ((graph p).ring r) • u m by
      refine K.induction (fun g m h => ?_) (fun _ _ a b => by simp only [smul_add, map_add, a, b]) m
      refine (X.prod Y).O.induction (fun d r k => box_deg_induction k (fun a ha b hb => ?_) fun _ _ a b => by simp only [add_smul, map_add, a, b])
        (fun _ _ a b => by simp only [add_smul, map_add, a, b]) r
      rw [hu _ _ (K.smul_mem (box_mem ha hb) h), hu g m h, Prod.fst_add, add, mul_comm, mul_smul, mul_comm, mul_smul, swap ha, smul_smul, ι.map_smul, smul_comm,
        (graph p).ring.map_mul, pair_fst, pair_snd, map_mul]; rfl⟩
    have : u m = 0 := ((graph p).descLin_toPull v m).symm.trans (by rw [← val, zero, map_zero, map_zero])
    rw [hu d m hm, smul_eq_zero_iff_eq] at this
    exact Point.mk_eq_zero.1 this
  suffices ∀ᶠ v in atTop, (p.ring (mon e χ.axis v) * p.ring (mon e χ.axis v)) • (graph p).fromPush _ ξ ∈
      (K.deg ((e.unit v, p.deg (e.unit v)) + d)).toAddSubgroup.map ((graph p).toPull K).toAddMonoidHom by
    obtain ⟨v, q, h, k⟩ := this.exists
    exact ⟨_, z.isPrime.mul_notMem (hy v) (hx v), q, (graph p).push_eq (π.map_mem h) (Mod.smul_mem _ (box_mem (mon_mem e _ v) (p.map_mem (mon_mem e _ v))) m)
      (by rw [LinearMap.map_smulₛₗ, map_mul, pair_fst, pair_snd, val]; exact k)⟩
  refine (graph p).pull_induction ((graph p).fromPush_mem m) (fun g h b hb q hq (deg : g + (p.deg h.1 + h.2) = p.deg d.1 + d.2) => ?_)
    fun _ _ a b => by filter_upwards [a, b] with v a b using smul_add (M := Y.A) (A := (graph p).pull K) .. ▸ add_mem a b
  obtain ⟨v, w, k⟩ := e.exists_add_unit (d.1 - h.1)
  filter_upwards [eventually_ge_atTop (v + w)] with r l
  obtain ⟨r, rfl⟩ := exists_add_of_le l
  refine ⟨_, K.smul_mem' (box_mem (mon_mem e χ.axis (w + w + r)) (Y.mul_mem (p.map_mem (mon_mem e χ.axis (v + v + r))) hb rfl)) hq (Prod.ext ?_ ?_),
    (((graph p).toPull K).map_smulₛₗ ..).trans ?_⟩
  · change e.unit _ + h.1 = e.unit _ + d.1
    simp only [e.unit_plus]; linear_combination (norm := abel) -k
  · change _ + g + h.2 = p.deg _ + d.2
    replace k := congrArg p.deg k
    simp only [e.unit_plus, map_add, map_sub] at k ⊢; linear_combination (norm := abel) deg + k
  · rw [smul_smul, map_mul, pair_fst, pair_snd]
    exact congrArg (· • (graph p).toPull K q) (by simp only [mon_add, Map.id_ring, RingHom.id_apply, map_mul]; ring)

variable (E : Y.Mod)

abbrev lowest (I : Ideal (X.prod X).A) [(X.prod X).Homog I] (s : S.ι → ℕ) : (X.prod Y).Mod := ((thicken p I).obj E).sub ((e.power s).map (cross p).ring • ⊤)

theorem exists_isoOn_lowest (I : Ideal (X.prod X).A) [(X.prod X).Homog I] {s} (le : I ≤ e.thick (s + 1)) :
    ∃ θ : E.tensor (p.pull (e.layer s)) ⟶ (graph p).pull (lowest p E I s), Y.IsoOn .univ θ.hom := by
  let K := lowest p E I s
  let κ (q : e.power s) (m) : K := ⟨(cross p).ring q • toThickening₂ E p I m, Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ q.2) trivial⟩
  have span (N : Submodule (X.prod Y).A K) (h : ∀ q m, κ q m ∈ N) (x) : x ∈ N := by
    refine N.comap_map_eq_of_injective (Submodule.injective_subtype _) |>.le (Submodule.smul_le (P := N.map (Submodule.subtype _)) |>.2 (fun r k => ?_) x.2)
    refine (Submodule.mkQ_surjective _).forall.2 fun ξ _ => Submodule.span_induction (Set.forall_mem_image.2 fun q k => ?_) (by simp)
      (fun _ _ _ _ a b => by rw [add_smul]; exact add_mem a b) (fun c _ _ a => by rw [smul_assoc]; exact Submodule.smul_mem _ c a) k
    exact Map.Pull.induction _ (fun m => ⟨_, h ⟨q, k⟩ m, rfl⟩) (fun _ _ a b => by rw [map_add, smul_add]; exact add_mem a b)
      (fun c _ a => by rw [LinearMap.map_smul, smul_comm]; exact Submodule.smul_mem _ c a) ξ
  obtain ⟨θ, hθ⟩ : ∃ θ : E.tensor (p.pull (e.layer s)) →ₗ[Y.A] (graph p).pull K, ∀ q m, θ (m ⊗ₜ p.toPull _ (toLayer X s q)) = (graph p).toPull K (κ q m) := by
    let u (q) : E →ₗ[Y.A] (graph p).Pull K := ⟨⟨fun m => (graph p).toPull K (κ q m), fun _ _ => .trans (congrArg _ (Subtype.ext (by simp only [κ, map_add, smul_add]; rfl))) (map_add ..)⟩,
      fun b m => (congrArg ((graph p).toPull K) (show κ q (b • m) = (X.snd Y).ring b • κ q m from Subtype.ext (by simp only [κ, LinearMap.map_smulₛₗ]; exact smul_comm ..))).trans
        ((((graph p).toPull K).map_smulₛₗ ((X.snd Y).ring b) (κ q m)).trans (by rw [pair_snd]; rfl))⟩
    let := Module.compHom (E →ₗ[Y.A] (graph p).Pull K) p.ring
    let v : e.power s →ₛₗ[(diagonal X).ring] E →ₗ[Y.A] (graph p).Pull K := ⟨⟨u, fun a b => LinearMap.ext fun m =>
      (congrArg _ (Subtype.ext (by simp only [κ, Submodule.coe_add, map_add, add_smul]; rfl))).trans (((graph p).toPull K).map_add (κ a m) (κ b m))⟩, fun r q => LinearMap.ext fun m =>
      (congrArg _ (Subtype.ext (by simp only [κ, Submodule.coe_smul, smul_eq_mul, map_mul, mul_smul]; rfl))).trans
        ((((graph p).toPull K).map_smulₛₗ ((cross p).ring r) (κ q m)).trans (by rw [graph_cross]; rfl))⟩
    let w : e.layer s →ₛₗ[p.ring] E →ₗ[Y.A] (graph p).Pull K := ⟨((diagonal X).descLin v).toAddHom, ((diagonal X).descLin v).map_smul⟩
    exact ⟨TensorProduct.lift (p.descLin w).flip,
      fun q m => LinearMap.congr_fun ((p.descLin_toPull w (toLayer X s q)).trans ((diagonal X).descLin_toPull v q)) m⟩
  have onto : ∀ x, x ∈ θ.range := Map.Pull.induction _ (span (θ.range.comap ((graph p).toPull K)) fun q m => ⟨_, hθ q m⟩) (fun _ _ => add_mem) fun _ _ => Submodule.smul_mem _ _
  refine ⟨⟨θ, fun h => Mod.tensor_induction h (fun g _ m hm _ hx d => ?_) fun _ _ a b => by rw [map_add]; exact add_mem a b⟩, .mk (injOn_iff.2 fun y _ ξ z => ?_) (.of_surjective onto)⟩
  swap
  · refine p.pull_induction hx (fun _ _ b hb _ k d' => (diagonal X).pull_induction k (fun _ l a ha q hq d'' => ?_)
      fun _ _ a b => by rw [map_add, smul_add, tmul_add, map_add]; exact add_mem a b) fun _ _ a b => by rw [tmul_add, map_add]; exact add_mem a b
    rw [LinearMap.map_smulₛₗ, tmul_smul, tmul_smul, θ.map_smul, θ.map_smul]
    refine Mod.smul_mem' _ hb (Mod.smul_mem _ (p.map_mem ha) (Set.mem_of_eq_of_mem (hθ q m) ((graph p).toPull_mem (M := K) (m := κ q m)
      (((thicken p I).obj E).smul_mem ((cross p).map_mem hq) (Mod.mk_mem _ ((X.snd Y).toPull_mem hm)))))) ?_
    obtain ⟨l, l'⟩ := l
    rw [← d, ← d', ← d'', cross_deg]
    change _ + (_ + (p.deg (l + 0) + (p.deg l' + g))) = _ + (_ + p.deg (_ + (l + l')))
    simp only [map_add, map_zero]; abel
  have := mt e.irr_le_iff.2 (p.irr_not_le y)
  push Not at this
  choose χ h using fun i => exists_den (this i).choose_spec
  obtain ⟨v, φ, w, d, -, -, sum, ops⟩ := (exists_layer_ops (X := X) χ).choose_spec s
  refine ⟨p.ring w, fun m => (y.ideal.comap p.ring).primeCompl.pow_mem (prod_pow_notMem h _) _ (Ideal.mem_of_dvd _ d m), ?_⟩
  have ex (α) : ∃ ψ : (graph p).pull K →ₗ[Y.A] E, ∀ q m, ψ ((graph p).toPull K (κ q m)) = p.ring (φ α (toLayer X s q)) • m := by
    obtain ⟨c, D, kills, lead, eq⟩ := ops α
    obtain ⟨Λ, hΛ, -⟩ := FirstVariableOperator.Kills.exists_eval E p (I := I) fun r k => kills r (le k)
    have val (r q m) : Λ (r • (κ q m).1) = (graph p).ring r • p.ring (D.hom q) • m := by rw [smul_smul, hΛ, D.along_eq p (lead · q q.2), mul_smul]
    have one (q m) : Λ (κ q m).1 = p.ring (D.hom q) • m := by simpa only [one_smul, map_one] using val 1 q m
    let N : Submodule (X.prod Y).A K := ⟨⟨⟨{x | ∀ r, Λ (r • x.1) = (graph p).ring r • Λ x.1}, fun a b r => by rw [Submodule.coe_add]; simp only [smul_add, map_add, a r, b r]⟩,
      fun r => by simp only [Submodule.coe_zero, smul_zero, map_zero]⟩, fun c x h r => by rw [Submodule.coe_smul, smul_smul, h, h, map_mul, mul_smul]⟩
    exact ⟨p.ring c • (graph p).descLin (M := K) ⟨⟨fun x => Λ x.1, fun _ _ => Λ.map_add ..⟩, fun r x => span N (fun q m r => by rw [val, one]) x r⟩,
      fun q m => by rw [eq, map_mul, mul_smul, ← one]; exact congrArg _ (Map.descLin_toPull ..)⟩
  choose ψ hψ using ex
  have : (∑ α, (TensorProduct.mk Y.A E _).flip (p.toPull _ (v α)) ∘ₗ ψ α) ∘ₗ θ = p.ring w • .id := TensorProduct.ext <| LinearMap.ext fun m => Map.Pull.ext _ <|
    Map.Pull.induction _ (fun q => by
      refine (LinearMap.sum_apply ..).trans (.trans ?_ (congrArg (m ⊗ₜ[Y.A] p.toPull _ ·) (sum (toLayer X s q)) |>.trans (by rw [LinearMap.map_smulₛₗ, tmul_smul]; rfl)))
      rw [map_sum, tmul_sum]
      exact sum_congr rfl fun α _ => by rw [LinearMap.map_smulₛₗ, ← smul_tmul, ← hψ, ← hθ]; rfl)
      (fun _ _ a b => by simp only [map_add, a, b]) fun _ _ a => by simp only [LinearMap.map_smulₛₗ, a]
  exact (LinearMap.congr_fun this ξ).symm.trans (by rw [LinearMap.comp_apply, show θ ξ = 0 from z, map_zero])

variable (X) in
structure Adds {B : Type*} [AddCommMonoid B] (P : X.Mod → B → Prop) : Prop where
  null (F : X.Mod) : X.Null F → P F 0
  iso (F G : X.Mod) (f : F ⟶ G) (x) : X.IsoOn .univ f.hom → (P F x ↔ P G x)
  extend (F G H : X.Mod) (i : F ⟶ G) (π : G ⟶ H) (x y) : (∀ m, π (i m) = 0) → X.ShortExact i.hom π.hom → P F x → P H y → P G (x + y)

variable {B : Type*} [AddCommMonoid B] {x : (S.ι → ℕ) → B}

theorem Adds.thicken {P : (X.prod Y).Mod → B → Prop} (h : Adds _ P) (layer : ∀ s, P ((graph p).push (E.tensor (p.pull (e.layer s)))) (x s)) (t) :
    P ((thicken p (e.thick t)).obj E) (∑ s ∈ below t, x s) := by
  suffices ∀ F : Finset (S.ι → ℕ), IsLowerSet (F : Set (S.ι → ℕ)) → ∀ (I) [(X.prod X).Homog I], I = ⨆ s ∉ F, e.power s → P ((Jets.thicken p I).obj E) (∑ s ∈ F, x s) from
    this _ (fun a b l m => by simp at m ⊢; exact fun i => (l i).trans_lt (m i)) _ (thick_eq t)
  intro F
  induction F using Finset.strongInduction with | _ F ih
  intro lower I _ q
  have le {s} (n : s ∉ F) : e.power s ≤ I := q ▸ le_iSup₂ (f := fun s _ => e.power s) s n
  obtain rfl | n := F.eq_empty_or_nonempty
  · have : Subsingleton ((Jets.thicken p I).obj E) := Submodule.Quotient.subsingleton_iff.2 <| by
      rw [top_unique (power_zero.ge.trans (le (notMem_empty 0))), Ideal.map_top, Submodule.top_smul]
    exact h.null _ fun m => Subsingleton.elim 0 m ▸ zero_mem _
  obtain ⟨s, m, max⟩ := F.exists_maximal n
  obtain ⟨θ, iso⟩ := exists_isoOn_lowest p E I (s := s) (q.trans_le (iSup₂_le fun r n => power_le_thick fun l => n (lower l m)))
  have low := (h.iso _ _ _ _ (isoOn_unit_graph p (lowest p E I s) fun r k x => Subtype.ext <| Submodule.smul_induction_on (p := ((cross p).ring r • · = 0)) x.2
    (fun c hc => (Submodule.mkQ_surjective _).forall.2 fun ξ _ => (smul_smul ..).trans <| (Submodule.Quotient.mk_eq_zero _).2 <| Submodule.smul_mem_smul
      (Ideal.map_mono ((Ideal.iSup_mul ..).trans_le (iSup_le fun i => power_succ e s i ▸ le fun m => by simpa using max m le_self_add i))
        ((Ideal.map_mul ..).ge (Ideal.mul_mem_mul (Ideal.mem_map_of_mem _ k) hc))) trivial) fun _ _ a b => by simp only [smul_add, a, b, add_zero])).2 <|
    (h.iso _ _ ((graph p).pushMap θ) _ (isoOn_push_graph p θ iso)).1 (layer s)
  let π : (Jets.thicken p I).obj E ⟶ (Jets.thicken p (I ⊔ e.power s)).obj E :=
    Mod.quotMap (𝟙 _) _ _ fun _ h => Submodule.smul_mono_left (Ideal.map_mono le_sup_left) h
  have ker : π.hom.ker = (e.power s).map (cross p).ring • ⊤ := (Submodule.ker_mapQ _ _ _ fun _ h => Submodule.smul_mono_left (Ideal.map_mono le_sup_left) h).trans <| by
    rw [show (𝟙 ((X.snd Y).pull E) : _ ⟶ _).hom = .id from rfl, Submodule.comap_id, Ideal.map_sup, Submodule.sup_smul, Submodule.map_sup, Submodule.mkQ_map_self, bot_sup_eq, Submodule.map_smul'', Submodule.map_top,
      Submodule.range_mkQ]
  rw [← add_sum_erase _ _ m]
  refine h.extend _ _ _ (Mod.incl _ _) π _ _ (fun m => ker.ge m.2) (.of_exact Subtype.val_injective (LinearMap.exact_iff.2 (ker.trans (Submodule.range_subtype _).symm))
    ((Submodule.mkQ_surjective _).forall.2 fun m => ⟨Submodule.mkQ _ m, rfl⟩)) low (ih _ (erase_ssubset m) (fun a b k n => mem_erase.2 ⟨?_, lower k (mem_of_mem_erase n)⟩) _ ?_)
  · rintro rfl; exact ne_of_mem_erase n ((max (mem_of_mem_erase n) k).antisymm k)
  · simp only [q, mem_erase, not_and_or, not_not, iSup_or, iSup_sup_eq, iSup_iSup_eq_left, sup_comm]

theorem Adds.jets {P : X.Mod → B → Prop} (h : Adds X P) (E : X.Mod) [Module.Finite X.A E] {t a b} (layer : ∀ s, P ((E.tensor (e.layer s)).twist (a + b)) (x s))
    (good : ∀ g ∈ e.cone, ((Jets.thicken (.id X) (e.thick t)).obj E).Good ((X.fst X).deg g + (a, b))) :
    P ((X.fst X).push (((Jets.thicken (.id X) (e.thick t)).obj E).twist (a, b))) (∑ s ∈ below t, x s) := by
  have := base.noetherian
  let Φ := Mod.twistFunctor (X := X.prod X) (a, b) ⋙ (X.fst X).pushFunctor
  let d (g) := (X.fst X).deg g + (a, b)
  have exact {F G H : (X.prod X).Mod} (i : F ⟶ G) (π : G ⟶ H) (z : ∀ m, π (i m) = 0) (c) (h : ∀ g, g - c ∈ e.cone → ∀ m ∈ G.deg (d g), π m = 0 → ∃ n, i n = m) :
      X.ExactOn .univ (Φ.map i).hom (Φ.map π).hom :=
    Mod.exactOn_of_deg _ _ (fun m => congrArg (·.hom m) (show Φ.map i ≫ Φ.map π = 0 by rw [← Φ.map_comp, Mod.hom_ext (f := i ≫ π) (g := 0) z, Φ.map_zero])) fun y _ g m k z =>
      have ⟨s, n, cone⟩ := e.exists_cone y g c
      have k := (Φ.obj G).smul_mem s.mem k
      ⟨_, n, (X.fst X).exists_pushMap (Mod.twistMap i (a, b)) k (h _ cone _ ((X.fst X).fromPush_mem (N := G.twist (a, b)) k)
        (((X.fst X).fromPush_pushMap (Mod.twistMap π (a, b)) _).symm.trans ((congrArg _ (((Φ.map π).hom.map_smul ..).trans (smul_eq_zero_of_right _ z))).trans (map_zero _))))⟩
  have inj {G H : (X.prod X).Mod} (π : G ⟶ H) (c) (h : ∀ g, g - c ∈ e.cone → ∀ m ∈ G.deg (d g), π m = 0 → m = 0) : X.InjOn .univ (Φ.map π).hom := by
    have := exact (0 : G ⟶ G) π (by simp) c fun g k m a z => ⟨0, (h g k m a z).symm⟩
    rw [Φ.map_zero] at this
    simpa [exactOn_iff, injOn_iff, eq_comm (a := (0 : Φ.obj G))] using this
  have surj {F G : (X.prod X).Mod} (i : F ⟶ G) (c) (h : ∀ g, g - c ∈ e.cone → ∀ m ∈ G.deg (d g), ∃ n, i n = m) : X.SurjOn .univ (Φ.map i).hom := by
    have := exact i (0 : G ⟶ G) (by simp) c fun g k m a _ => h g k m a
    rw [Φ.map_zero] at this
    simpa [exactOn_iff, surjOn_iff] using this
  have sat (F : (X.prod X).Mod) (y c) (r : ∀ g, g - c ∈ e.cone → F.Good (d g)) := h.iso _ _ (Φ.map F.toH) y <|
    .mk (inj _ c fun g k _ m z => (r g k).eq_zero m (toH_eq_zero.1 z)) (surj _ c fun g k _ m => ((r g k).exists m).imp fun _ => And.right)
  refine (sat _ _ 0 fun g c => good g (sub_zero g ▸ c)).2 (Adds.thicken (P := fun F y => P (Φ.obj (F.H 0)) y ∧ ∃ c, ∀ g, g - e.unit c ∈ e.cone → (F.H 1).deg (d g) = ⊥) (.id X) E
    ⟨fun F n => ⟨?_, 0, fun _ _ => (Submodule.eq_bot_iff _).2 fun _ _ => n.H_eq_zero _⟩, fun F G f y i => ?_, fun F G H i π _ _ _ s ⟨a, c, u⟩ ⟨b, c', v⟩ => ?_⟩ (fun s => ?_) t).1
  · have := inj (0 : F.H 0 ⟶ F) 0 fun _ _ _ _ _ => n.H_eq_zero _
    rw [Φ.map_zero] at this
    exact h.null _ (Mod.apply_mem_torsion (𝟙 _) fun y m => injOn_iff.1 this y trivial m rfl)
  · have bij := Mod.mapH_bijective i
    exact and_congr (h.iso _ _ (Φ.map (Mod.mapH f 0)) y (.mk (inj _ 0 fun _ _ _ _ z => (bij 0).1 (z.trans (map_zero _).symm)) (surj _ 0 fun _ _ m _ => (bij 0).2 m)))
      (exists_congr fun _ => forall₂_congr fun _ _ => ⟨Mod.eq_bot_of_surjective (Mod.mapH f 1) (bij 1).2, Mod.eq_bot_of_injective (Mod.mapH f 1) (bij 1).1⟩)
  · have z := (s.exact₂ 0).apply_apply_eq_zero
    refine ⟨h.extend _ _ _ (Φ.map (Mod.mapH i 0)) (Φ.map (Mod.mapH π 0)) _ _ (fun m => congrArg (·.hom m) (show Φ.map (Mod.mapH i 0) ≫ Φ.map (Mod.mapH π 0) = 0 by
      rw [← Φ.map_comp, Mod.hom_ext (f := Mod.mapH i 0 ≫ Mod.mapH π 0) (g := 0) z, Φ.map_zero])) (.of_on (inj _ 0 fun _ _ _ _ z => s.injective (z.trans (map_zero _).symm))
        (exact _ _ z 0 fun _ _ m _ => (s.exact₂ 0 m).1) (surj _ _ fun g k _ m => (s.exact₃ 0 _).1 ((u g k).le (s.δ_mem m)))) a b, c + c', fun g k => s.bot₂ (u g ?_) (v g ?_)⟩
    exacts [by simpa using add_mem k (e.sub_mem_cone (le_self_add (a := c) (b := c'))), by simpa using add_mem k (e.sub_mem_cone (le_add_self (a := c') (b := c)))]
  let L := E.tensor ((Map.id X).pull (e.layer s))
  obtain ⟨c, r⟩ := e.exists_goodFrom (L.twist (a + b))
  have D (g) : (diagonal X).deg (d g) = g + (a + b) := show g + a + (0 + b) = _ by abel
  have good (g) (k : g - e.unit c ∈ e.cone) : ((diagonal X).push L).Good (d g) := (Embedded.goodFrom_push (X := X.prod X) inferInstance (e' := e) (diagonal X)
    (fun v => ⟨v ∘ .inl + v ∘ .inr, (e.unit_plus ..).symm⟩) (D g ▸ Embedded.goodFrom_twist.1 (r.up k))).at (by simp)
  refine ⟨(sat _ _ _ good).1 ?_, c, fun g k => (good g k).higher 0⟩
  let i : Φ.obj ((diagonal X).push L) ≅ (E.tensor (e.layer s)).twist (a + b) := pushIso _ (.id X) (((diagonal X).push L).twist (a, b)) (L.twist (a + b)) ((diagonal X).fromPush L).toAddMonoidHom
    (fun x n => (((diagonal X).fromPush L).map_smulₛₗ _ n).trans (by rw [pair_fst]; rfl)) (fun g => show Set.BijOn _ _ (SetLike.coe (L.deg (g + (a + b)))) from D g ▸ (diagonal X).bijOn_fromPush L (d g)) ≪≫
      (Map.pushId _).symm ≪≫ (Mod.twistFunctor _).mapIso (Mod.tensorCongr (.refl E) (Map.pullId _))
  exact (h.iso _ _ i.hom _ (.of_bijective (Mod.equiv i).bijective)).2 (layer s)

end GaussianVarieties.Jets
