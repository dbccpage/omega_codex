import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Global.CellHypotheses
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Global.SubmoduleOfSubspace

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda.Plane.HasPencils
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Model Model.Over RamanujanBound NearSectionPair Matrix
open Grand.Limit (Divisors)
open FormsAsCovers.Summit.Products (xs relLength_mono₂ relLength_triangle₂ relLength_eq_zero_of_le)

local notation "I" => ℕ × ℕ × ℕ

variable {F Ω P ι κ β : Type} [OpField F] [OpField Ω] [Divisors P] {d n : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} [Consts Y.C F] [Serves Y.C F] {M : Y.Mod H} [Fintype ι]
  [Fintype κ] [Fintype β] [DecidableEq ι] [DecidableEq κ] {S : Exchange Y.C F} {T : NearSectionPair H S} {L : Flat fun _ => M} {φ : F →ₒ Ω} {W : Plane S φ T.reserved} {a o : Deg H} {b : ι → Deg H}
  {c : κ → Deg H} {k : ι → ℕ} {l : κ → ℕ} {ε μ : ℝ} {G : Ground} {J : G.Tame tripleUltrafilter} {U V : Set Site} {𝒵 : T.Family L fun _ : Unit => o}

omit [Serves Y.C F] [Fintype ι] in
theorem _root_.FormsAsCovers.Summit.Prime.Yoneda.NearSectionPair.Room.fresh_id (R : T.Room) (b : ι → Deg H) (r j) : R.Fresh (b j) (b r) ((1 : Matrix ι ι (I → Y.Ring)) r j) := by
  rw [one_apply]; split
  · exact ⟨fun _ => Y.all.one (by simp [*]), .of_fixed smul_one, Y.seq.map_one ▸ Y.wide.one (by simp [*])⟩
  exact ⟨fun _ => zero_mem _, .of_fixed smul_zero, Y.seq.map_zero ▸ zero_mem _⟩

omit [Serves Y.C F] in
theorem push_id (R : T.Room) (v) : push L (fun r j => (R.fresh_id b r j).free.maps M) v = .id := LinearMap.ext fun x => funext fun r => by
  rw [push_apply, Fintype.sum_eq_single r fun j n => ((R.fresh_id b r j).lim L ..).trans <| by
    rw [one_apply_ne' n, RingHom.map_zero]; simpa using act_sum L (α := Empty) (b := b r + T.deg v) (s := 0) nofun (x j), (R.fresh_id b r r).lim, one_apply_eq, RingHom.map_one, Free.act_one]; rfl

omit [Serves Y.C F] [DecidableEq κ] in
theorem _root_.FormsAsCovers.Summit.Prime.Yoneda.NearSectionPair.Room.piece_le {R : T.Room} {f : κ → ι → _} (fresh : ∀ r j, R.Fresh (b j) (c r) (f r j)) {j s v} (k : R.Fresh o (b j) s) (z : 0 ≤ v) :
    (𝒵 v).map (push L (fun r _ => ((fresh r j).mul k).free.maps M) _) ≤ Room.image 𝒵 fresh (v + 1) := by
  rintro _ ⟨x, m, rfl⟩
  refine ⟨Pi.single j _, Submodule.le_comap_single_pi _ (Room.mem_span z (k.add _) m), funext fun r => ?_⟩
  rw [push_apply, push_apply, Fintype.sum_eq_single j fun _ n => by rw [Pi.single_eq_of_ne n, LinearMap.map_zero], Pi.single_eq_same, Fintype.sum_unique, (fresh r j).lim, ((fresh r j).mul k).lim]
  exact ((fresh r j).add _).comp L (k.add _) _

theorem _root_.FormsAsCovers.Summit.Prime.Yoneda.Close.trans {A B C : Submodule Fᵐᵒᵖ (β → F)} (h : Close ε A B) (k : Close μ B C) : Close (ε + μ) A C :=
  ⟨(relLength_triangle₂ ..).trans (add_le_add h.1 k.1), ((relLength_triangle₂ ..).trans (add_le_add k.2 h.2)).trans_eq (add_comm ..)⟩

variable (h : W.HasPencils) (clears : T.Clears) (count : U.Countable) (N : Link J S.toTwin) {A : T.Sited L N.order o n} {Z : Submodule (Up W.E)ᵐᵒᵖ ((Σ _ : Unit, Fin n) → Up W.E)}
  (same : W.Matches (fun _ => A.1) 𝒵 Z) (stable : W.IsStable V 𝒵) (keeps : ∀ z : Up W.E, Lies (T.free '' Uᶜ) z → ∀ x ∈ Z, z • x ∈ Z)
include h clears same stable keeps

theorem hasGenericLength_span (above : T.Above o a) (ample : T.Ample L a) : T.HasGenericLength a ((T.room count).span 𝒵) :=
  ⟨ample, (T.room count).preserves_scalar 𝒵, (stable.one · |>.preserves), fun p => h.exists_rate clears count same stable keeps (above.add p) (ample.add p)⟩

set_option maxHeartbeats 1000000 in
theorem mean [Nonempty κ] (B : ∀ j, T.Sited L N.order (b j) (k j)) (C : ∀ r, T.Sited L N.order (c r) (l r)) (above : ∀ j, T.Above o (b j) ∧ T.Full L (b j)) (ample : ∀ r, T.Full L (c r))
    {f : κ → ι → I → Y.Ring} (fresh : ∀ r j, (T.room count).Fresh (b j) (c r) (f r j)) {Q} (red : N.Reduces W Q) {x : Matrix (Σ j, Fin (k j)) β Q.ring} {σ : Matrix _ _ Q.ring}
    (val : σ.map Q.ring.subtype = W.lift (pushMat (B · |>.1) (C · |>.1) (fresh · · |>.free.maps M))) (full : Mx.rk (x.map Q.ρ) = Mx.rk (x.map Q.ring.subtype))
    (spans : Close 0 (Mx.img (x.map Q.ring.subtype)) (Room.hull A.1 (B · |>.1) Z ((T.room count).fresh_id b))) (μ0 : 0 < μ) (ε0 : 0 < ε) :
    ∀ᶠ t : ℝ × ℝ in 𝓝 (μ, 0), ∀ ⦃θ y z⦄, θ.2 = t.1 → W.Scalar θ y z → W.Commutes V θ z → W.MatchesCellLattice Q y θ μ t.2 →
      Mean θ (fun v => |xs ((T.family b (T.generic ((T.room count).span 𝒵)) v).map (push L (fresh · · |>.free.maps M) _)) ((T.family c (T.generic ⊥)).box θ z v) -
        μ * Mx.rk ((σ * x).map Q.ρ) * v.1|) ε := by
  have rated (j) := h.hasGenericLength_span clears count N same stable keeps (above j).1 (above j).2.1
  have grows := h.grows clears count same stable keeps B ((T.room count).fresh_id b) (above · |>.imp_right (·.1)) fun j => ⟨(above j).2.1, (above j).1.isConvex⟩
  replace grows : Grows (fun v => mass (.pi .univ fun j => T.generic ((T.room count).span 𝒵) (b j + T.deg v))) _ :=
    Tendsto.congr (fun v => by dsimp only; rw [push_id (T.room count), Submodule.map_id]) grows
  simp only [← sub_eq_zero.1 (abs_nonpos_iff.1 spans.abs_le), mass_img] at grows
  refine (h.side clears (above · |>.2) red (B · |>.1)).mean (h.side clears ample red (C · |>.1)) clears fresh (fun v x k r _ => ?_) val (x := x) full
    (fun s fit v w p e => Submodule.ext fun x => forall₂_congr fun i _ => SetLike.ext_iff.1 ((rated i).pure h clears N.order s.1 s.poly s.lies s.unit (stable.keeps fit).preserves p e) (x i))
    ((HasGenericLength.tendsto_family h clears N.order rated grows 0).congr fun _ => by rw [add_zero]) (fun ε pos => ?_) μ0 ε0
  · rw [push_apply]
    exact Submodule.sum_mem _ fun j _ => Set.mem_of_eq_of_mem ((fresh r j).lim L ..) ((preserves_bot (fresh r j).wide).generic.2 (add_sub_add_right_eq_sub ..) (k j trivial))
  obtain ⟨E, lt⟩ := exists_finite _ (sub_lt_self (mass (Room.hull A.1 (B · |>.1) Z ((T.room count).fresh_id b))) (half_pos pos))
  obtain ⟨p, near, k⟩ := Room.matches_iSup (B · |>.1) same (fun (p : {p : ι × _ // (T.room count).Fresh o (b p.1) p.2}) r _ => (((T.room count).fresh_id b r _).mul p.2).free.maps M) E _ (half_pos pos)
  have le := iSup_comp_le _ (Subtype.val : E → _) |>.trans (le_refl (Room.hull A.1 (B · |>.1) Z ((T.room count).fresh_id b)))
  refine ⟨p, (spans.trans ((Close.of_mass ((relLength_eq_zero_of_le le).trans_le (half_pos pos).le) (by rw [relLength_eq_zero_of_le le]; linarith)).trans near)).mono (by simp),
    k.mono fun u k => (k.and (eventually_ge_atTop 1)).mono fun v k => le_trans ?_ (k.1.2.trans (by nlinarith [one_le_area k.2]))⟩
  refine relLength_mono₂ le_rfl (iSup_le fun t => (Room.piece_le ((T.room count).fresh_id b) t.1.2 (zero_le_one.trans k.2)).trans ?_)
  rintro _ ⟨x, m, rfl⟩
  exact Set.mem_of_eq_of_mem congr($(push_id (T.room count) (v + 1)) x) fun j k => le_generic (rated j).kept _ (m j k)

end FormsAsCovers.Summit.Prime.Yoneda.Plane.HasPencils
