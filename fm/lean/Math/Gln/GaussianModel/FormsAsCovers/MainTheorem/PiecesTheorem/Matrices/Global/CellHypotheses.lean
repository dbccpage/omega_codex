import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Global.BoundedDegreeGeneration
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Global.LongBoxRanks
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.ConcreteModel.EvenLine

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Model Model.Over RamanujanBound NearSectionPair Matrix
open Grand.Limit (Divisors)
open FormsAsCovers.Summit.Products (xs relLength_map_left relLength_mono₂ relLength_nonneg relLength_triangle₂ relLength_eq_zero_of_le)

variable {F Ω P ι α β : Type} [OpField F] [OpField Ω] [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} [Consts Y.C F] {M : Y.Mod H} [Fintype ι] [Fintype α] [Fintype β]
  {S : Exchange Y.C F} {T : NearSectionPair H S} {L : Flat fun _ => M} {φ : F →ₒ Ω} {W : Plane S φ T.reserved} {a : Deg H} {b : ι → Deg H} {u v w θ : ℝ × ℝ} {ε : ℝ} {B : Ground} {A : B.Tame tripleUltrafilter}

omit [Fintype ι] in
theorem pi_sup_range {U V : ι → Type} [∀ i, AddCommGroup (U i)] [∀ i, Module Fᵐᵒᵖ (U i)] [∀ i, AddCommGroup (V i)] [∀ i, Module Fᵐᵒᵖ (V i)] (N) (f : ∀ i, U i →ₗ[Fᵐᵒᵖ] V i) :
    Submodule.pi .univ N ⊔ (LinearMap.piMap f).range = .pi .univ fun i => N i ⊔ (f i).range :=
  (sup_le (Submodule.pi_mono fun _ _ => le_sup_left) (by rintro _ ⟨x, rfl⟩ i -; exact Submodule.mem_sup_right ⟨_, rfl⟩)).antisymm fun x m => by
    simp only [Submodule.mem_pi, Set.mem_univ, true_imp_iff, Submodule.mem_sup, LinearMap.mem_range, exists_exists_eq_and] at m ⊢
    choose y k z e using m; exact ⟨y, k, z, funext e⟩

theorem rk_compl [DecidableEq α] {z : Matrix α β F} {w : Matrix β α F} (e : z * w * z = z) : Mx.rk (1 - z * w) = Fintype.card α - Mx.rk z := by
  obtain ⟨p, q⟩ := And.intro (Mx.rk_sylvester (1 - z * w) z) (Mx.rk_add_le (1 - z * w) (z * w))
  rw [Matrix.sub_mul, Matrix.one_mul, e, sub_self, Mx.rk_zero] at p; rw [sub_add_cancel, Mx.rk_one] at q; linarith [Mx.rk_mul_le_left z w]

abbrev Order.reduction {K : Type} [OpField K] [Consts K F] (𝒪 : Order K F) (R : Subring (Up F)) (le : 𝒪.ring ≤ R) (ρ : R →+* Ω)
    (const : ∀ {α : Type} [Fintype α] (k : Matrix α α (Up K)), Mx.rk (k.map fun c => ρ ⟨_, le (𝒪.const c)⟩) = Mx.rk k) : Reduction (Up F) where
  ring := R
  Λ := Ω
  ρ := ρ
  proj {α β} _ _ z := by
    classical
    obtain ⟨w, reg, -⟩ := Mx.regular z
    obtain ⟨k, u, mem, small, e⟩ := 𝒪.bezout (1 - z * w)
    have l := (congrArg Mx.rk e).ge.trans (Mx.rk_mul_le_left ..)
    have big := ((rk_hom (emb _ (Up F)) k).trans_le small).trans l
    have same := (const k).trans (small.antisymm (l.trans ((Mx.rk_mul_le_right ..).trans_eq (rk_hom ..))))
    obtain ⟨k', val, rank⟩ : ∃ x : Matrix α α R, k.map (emb _ (Up F)) = x.map R.subtype ∧ Mx.rk (x.map ρ) = Mx.rk (1 - z * w) := ⟨k.map fun c => ⟨_, le (𝒪.const c)⟩, rfl, same⟩
    obtain ⟨u, rfl⟩ : ∃ x : Matrix α α R, x.map R.subtype = u := ⟨of fun i j => ⟨_, le (mem i j)⟩, rfl⟩
    rw [val] at e big
    refine ⟨1 - k' * u, ?_⟩
    simp only [← RingHom.mapMatrix_apply, map_sub, _root_.map_one, _root_.map_mul]; simp only [RingHom.mapMatrix_apply]
    refine ⟨?_, ⟨w * (1 - k'.map R.subtype * u.map R.subtype), ?_⟩, ?_⟩
    · rw [Matrix.sub_mul, Matrix.mul_assoc, cancel_of_rk big (z := 0) (by simp only [← Matrix.mul_assoc, e]; simp [Matrix.sub_mul, reg])]; simp
    · rw [← Matrix.mul_assoc, eq_comm, ← sub_eq_zero, ← one_sub_mul, mul_one_sub, ← mul_assoc, e, sub_self]
    rw [rk_compl, rank, rk_compl reg, sub_sub_cancel]
    simp only [← Matrix.map_mul]
    refine congrArg (Matrix.map · _) (Matrix.map_injective R.subtype_injective ?_)
    simp only [Matrix.map_mul]; rw [mul_assoc, cancel_of_rk big (z := 1) (by simp only [← mul_assoc, e, _root_.mul_one]), _root_.mul_one]

set_option maxHeartbeats 1000000 in
theorem NearSectionPair.Clears.exact [Serves Y.C F] (c : T.Clears) (ample : T.Ample L a) (e : T.Letter M a) : e.IsExact L := fun u z v w x w0 p h o l m n => by
  have key {δ : ℝ} (pos : 0 < δ) {w} (l : v + (u + (δ, δ)) ≤ w) : e.π L w (z • x) = Free.act L _ _ (up T.ι z) (e.π L v x) := by
    obtain ⟨z, on, rfl⟩ := exists_rep (J := T.spare) Set.subset_union_right o
    obtain ⟨C⟩ := (c p h).nonempty (fun q _ => T.ι.lies_iff.2 (on.apply q)) T.spare pos
    have sub : T.reserved ∪ .range T.spare ⊆ T.reserved := Set.union_subset le_rfl Set.subset_union_right
    have eq : Y.seq C.σ * up T.ι (mk₃ z) = Y.seq (C.β · ()) := by
      rw [up_mk, seq_apply, seq_apply, ← RingHom.map_mul, ← sub_eq_zero, ← RingHom.map_sub]
      exact null_mono C.null fun q => rkOf_le_of_dvd (A := Y.Fn) (C.dvd q ())
    have δ0 : 0 ≤ (δ, δ) := ⟨pos.le, pos.le⟩
    have k : u + v + (δ, δ) ≤ w := by rwa [add_comm u, add_assoc]
    have le := (le_add_of_nonneg_right δ0).trans k
    have wide {a w} (l : u + v ≤ w) := wideSec_mono (T.step (a := a) ((add_comm ..).trans_le l)) (T.poly_mem p h)
    obtain ⟨_, same, narrow, -⟩ := C.narrow.exists (a + T.deg w)
    rw [← same] at narrow
    refine (C.narrow.bijective L _).1 ?_
    rw [e.π_one L le (h.mem m), Free.act_act L (NearSectionPair.one_mem (add_le_add le_rfl (T.mono le))) narrow, Free.act_act L (wide le) narrow, _root_.mul_one, ← seq_apply, eq, Letter.π, Letter.π,
      ← e.f.lim_act L C.den (fun q => (C.lies q).1.mono sub) δ0 k, ← e.f.lim_act L (C.num · ()) (fun q => ((C.lies q).2.1.apply _).mono sub) (add_nonneg p δ0) l,
      T.π_act L e.good (T.poly_mem p h) (add_comm ..).le m (h.mem m), Free.act_act L (wide le_rfl) (T.wide C.den δ0 k), eq]
  refine eq_of_mass (F := Y.flat.C) fun ε pos => ?_
  obtain ⟨δ, ⟨thin, -⟩, (pos : 0 < δ)⟩ := (((ample.generates w0).thin ε pos).and self_mem_nhdsWithin).exists
  have δ0 : 0 ≤ (δ, δ) := ⟨pos.le, pos.le⟩
  have le : w ≤ w + (δ, δ) := le_add_of_nonneg_right δ0
  have val := tendsto_nhds_unique (tendsto_const_nhds (x := reach M (a + T.deg w) (a + T.deg (w + (δ, δ))) 1)) (len_seq L (a := a + T.deg w) (b := a + T.deg (w + (δ, δ))) (s := 1) (fun _ => Y.all.one (by simpa using T.nonneg δ0)) (by simpa using T.isConvex δ0))
  have sum := (mass_map (Free.act L (a + T.deg w) (a + T.deg (w + (δ, δ))) 1) ⊤).trans (tendsto_nhds_unique (L.tendsto_dim _) tendsto_const_nhds)
  specialize thin 1 (Y.all.one (T.nonneg δ0)) isUnit_one
  rw [Submodule.map_top, top_inf_eq] at sum; rw [add_assoc, ← map_add] at thin; rw [RingHom.map_one] at val
  refine (mass_mono (Y := (Free.act L _ (a + T.deg (w + (δ, δ))) 1).ker) ((Submodule.span_singleton_le_iff_mem ..).2 ?_)).trans (by change len _ + _ = _ at sum; linarith [thin.trans_eq (congrArg (· + ε) val)])
  rw [LinearMap.sub_mem_ker_iff, ← e.π_one L le n, key pos (by rw [← add_assoc]; exact add_le_add l le_rfl),
    Free.act_act L (wideSec_mono (T.step l) (T.poly_mem p h)) (NearSectionPair.one_mem (add_le_add le_rfl (T.mono le))), one_mul]

structure Link.Reduces (N : Link A S.toTwin) (W : Plane S φ T.reserved) (C : Reduction (Up W.E)) : Prop where
  le {x : Up F} : x ∈ N.ring → up W.j x ∈ C.ring
  narrow (k : ℕ) {ε : ℝ} : 0 < ε → ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ (z : Matrix (Fin k) (Fin k) (Up F)) (x : Matrix (Fin k) (Fin k) C.ring), (∀ a b, S.IsSample (t, t) (z a b)) → k - t ≤ Mx.rk z →
    x.map C.ring.subtype = W.lift z → k - ε ≤ Mx.rk (x.map C.ρ)

set_option maxHeartbeats 400000 in
theorem Link.Reduces.exists_letters [Serves Y.C F] {N : Link A S.toTwin} {C : Reduction (Up W.E)} (h : N.Reduces W C) {k} (U : T.Frame L N.order a k) (p : 0 < ε) :
    ∃ (n : ℕ) (e : Fin n → T.Letter M a), ∀ G : Matrix (Fin k) (Fin n) C.ring, G.map C.ring.subtype = W.lift (mx U.G e) → Mx.rk U.P ≤ Mx.rk (G.map C.ρ) + ε := by
  obtain ⟨_, z, sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (h.narrow k p)
  obtain ⟨t, lt⟩ := exists_rat_btwn (Set.mem_Ioi.1 z)
  obtain ⟨n, e, -, -, q, s, hq, hs, eq, large⟩ := U.narrow (Rat.cast_pos.1 lt.1) lt.1
  obtain ⟨c, same⟩ : ∃ c : Up Y.C →+* C.ring, ∀ x, C.ring.subtype (c x) = up W.j (emb _ (Up F) x) :=
    ⟨((up W.j).toRingHom.comp (emb (Up Y.C) (Up F)).toRingHom).codRestrict C.ring fun c => h.le (x := emb _ _ c) (N.mem_ring.2 (N.isLocal (N.order.const c))), fun _ => rfl⟩
  have const : (U.P.map c).map C.ring.subtype = W.lift U.one := Matrix.ext fun _ _ => same _
  have lift {l} {z : Matrix (Fin l) (Fin k) (Up F)} (m : ∀ a b, S.IsSample ((t : ℝ), (t : ℝ)) (z a b)) : ∃ x : Matrix (Fin l) (Fin k) C.ring, x.map C.ring.subtype = W.lift z :=
    ⟨of fun a b => ⟨up W.j (z a b), h.le (N.mem_ring.2 (N.sample (m a b)).1)⟩, Matrix.ext fun _ _ => rfl⟩
  obtain ⟨⟨x, ex⟩, y, ey⟩ := And.intro (lift hq) (lift hs)
  refine ⟨n, e, fun G val => ?_⟩
  replace eq : U.P.map c * x = G * y := Matrix.map_injective C.ring.subtype_injective <| by
    beta_reduce
    rw [Matrix.map_mul, Matrix.map_mul, ex, ey, val, const, ← Matrix.map_mul, ← Matrix.map_mul, eq]
  have l := Mx.rk_sylvester ((U.P.map c).map C.ρ) (x.map C.ρ)
  have rank : Mx.rk (U.P.map (C.ρ.comp c)) = Mx.rk U.P := Mx.rk_map (norm_hom (C.ρ.comp c)) U.P
  rw [RingHom.coe_comp, ← Matrix.map_map] at rank
  rw [← Matrix.map_mul, eq, Matrix.map_mul, rank, Fintype.card_fin] at l
  rw [Fintype.card_fin] at large
  linarith [sub lt q x hq large ex, Mx.rk_mul_le_left (G.map C.ρ) (y.map C.ρ)]

namespace Plane.HasPencils
variable [Serves Y.C F] (h : W.HasPencils)
include h

set_option maxHeartbeats 800000 in
theorem side [DecidableEq ι] (clears : T.Clears) (full : ∀ i, T.Full L (b i)) {N : Link A S.toTwin} {C : Reduction (Up W.E)} (red : N.Reduces W C) {k : ι → ℕ} (U : ∀ i, T.Frame L N.order (b i) (k i)) :
    W.Side C U (T.family b (T.generic ⊥)) := by
  have ample (i) := (full i).toAmple
  have mem (i e r) : up W.j ((U i).G e r) ∈ C.ring := red.le (N.local_G (U i) (fun _ : Unit => e) r ())
  have top (a) : T.generic (L := L) ⊤ a = ⊤ := top_unique (le_generic (L := L) (N := ⊤) (fun _ _ m => ⟨steady_mem m, fun _ _ _ _ _ => trivial⟩) a)
  have size (i) := (ample i).self.tendsto_dim (U i)
  refine ⟨mem, (clears.exact <| ample ·), ?_, fun s v w p e => Submodule.ext fun x => forall₂_congr fun i _ => SetLike.ext_iff.1 (((ample i).hasGenericLength_of_ample N.order).pure h clears N.order s.1 s.poly s.lies s.unit
    (preserves_bot (T.poly_mem s.1 s.poly)) p e) (x i), fun Θ {ε} p => ?_⟩
  · refine Tendsto.congr (fun v => by rw [add_zero]; simp only [top, Submodule.pi_top]) <| HasGenericLength.tendsto_family h clears N.order (N := ⊤) (fun i => ⟨ample i, fun _ _ m => ⟨steady_mem m, fun _ _ _ _ _ => trivial⟩,
      fun p => ⟨Y.wide.one (T.nonneg p), fun _ _ _ _ _ => trivial⟩, fun _ => ⟨0, by simp [relLength_eq_zero_of_le]⟩⟩) ((h.spans ample).grows_of (r := ∑ i, Mx.rk (U i).P) size (fun _ _ _ _ => by simp [top])
        (by simpa only [top, Submodule.pi_top, mass, Rk_rows, Finset.sum_div] using tendsto_finsetSum .univ fun i _ => size i)) 0
  obtain ⟨η, η0, small⟩ := exists_pos_mul_lt p (Fintype.card ι)
  choose n e near using fun i => h.exists_letters (full i) clears (U i) Θ η0
  choose r f large using fun i => red.exists_letters (U i) η0
  have rows (i) : ∀ᶠ l in atTop, ∃ (E : Fin l → T.Letter M (b i)) (x y : _), E ∘ x = e i ∧ E ∘ y = f i := (eventually_ge_atTop (n i + r i)).mono fun _ le => by
    obtain ⟨l, rfl⟩ := exists_add_of_le le
    exact ⟨Fin.append (Fin.append (e i) (f i)) fun _ => T.plain (ξ := 0) ⟨⟨fun _ _ => by simp, by simp⟩, (ample i).self.big, (ample i).self.steady⟩, fun g => (g.castAdd _).castAdd l,
      fun g => (g.natAdd _).castAdd l, by simp [Function.comp_def], by simp [Function.comp_def]⟩
  obtain ⟨l, all⟩ := (eventually_all.2 rows).exists
  choose E x y ex ey using all
  obtain ⟨rfl, rfl⟩ := And.intro (funext ex) (funext ey)
  refine ⟨l, E, (Finset.sum_le_sum fun i _ => (large i (of fun r g => ⟨_, mem i (E i (y i g)) r⟩) rfl).trans
    (add_le_add (Mx.rk_submatrix_le (of fun r g => C.ρ ⟨_, mem i (E i g) r⟩) id (y i)) le_rfl)).trans
    (Finset.sum_add_distrib.trans_le (add_le_add le_rfl (by simpa using small.le))), ?_⟩
  filter_upwards [eventually_all.2 near, Ioc_mem_nhdsGT one_pos] with t near le θ _ z bound scalar γ _ G sub
  refine .of_le bound.1 ?_
  filter_upwards [eventually_all.2 fun i => near i bound.2.le scalar, eventually_ge_atTop t] with s near high
  filter_upwards [eventually_all.2 near, eventually_ge_atTop t] with p near long
  classical
  let V (i) := (W.cover L G ((p, s) - (t, t)) (p, s)).range.comap (.single _ (fun i => L.mod.obj (b i + T.deg (p, s))) i)
  refine (relLength_mono₂ le_rfl (B' := .pi .univ fun i => V i ⊔ T.divisible L (b i) (up T.ι z) θ (p, s)) ?_).trans ?_
  · exact (pi_sup_range ..).ge.trans (sup_le_sup_right (fun v m => Finset.univ_sum_single v ▸ Submodule.sum_mem _ fun i _ => m i trivial) _)
  rw [← Submodule.pi_top .univ, xs, ← mass_sub (Submodule.pi_mono fun _ _ => le_top), mass_pi, mass_pi, ← Finset.sum_sub_distrib]
  refine (Finset.sum_le_card_nsmul _ _ (η * p) fun i _ => (mass_sub le_top).trans_le (near i _ fun g v => ?_)).trans (by simp; nlinarith only [small, long, le.1])
  obtain ⟨c, eq⟩ := sub i (x i g)
  refine ⟨Pi.single ⟨i, c⟩ v, funext fun j => (cover_apply ⟨t, le, rfl⟩ (sub_nonneg.2 ⟨long, high⟩) (sub_add_cancel ..) ..).trans ?_⟩
  obtain rfl | ne := eq_or_ne j i
  · rw [Fintype.sum_eq_single c (by simp +contextual [π_zero]), Pi.single_eq_same, eq]; simp
  simp [ne, π_zero]

end FormsAsCovers.Summit.Prime.Yoneda.Plane.HasPencils
